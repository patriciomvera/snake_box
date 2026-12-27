import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s31819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 101165002326036) (lf 57349)) (node (lf 1564815) (lf 702640709660016656) (lf 8707908148962381332554) (lf 1564815)) (node (lf 15637995657) (lf 9150449853951027707962) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 97862910705714) (lf 16712016103) (lf 16712016103))) (node (node (lf 1188972292932182020) (lf 3293523) (lf 8560118002699601379364) (lf 1188972292932182020)) (node (lf 101716168335497) (lf 927827290380140572) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020455122562727954) (lf 1117005965339394126) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084186217) (lf 108864469893190) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 12348522552) (lf 10035172900632860393480)) (node (lf 101167016476820) (lf 783718700582027304) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398278219) (lf 860288693293219852) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186360) (lf 7231889363602151653384) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416458889) (lf 927848737299611694) (lf 990889782341763122) (lf 12416458889)) (node (lf 33539064438813) (lf 1080969471201902636) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 1004411579561197604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 93467883945996) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1138823) (lf 3359031) (lf 801722105317441556) (lf 1138823)) (node (lf 319523) (lf 819734300642869264) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 105559559340096) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 122607895019576) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3277149) (lf 1044925281288912932) (lf 9597722763)) (node (lf 102816082649227) (lf 837755297698627612) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 1117010363385905238) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255348851) (lf 1062972121699680338) (lf 8255348851) (lf 8255348851))) (node (node (lf 82814444134824463330082835) (lf 107212048171024) (lf 111063828348996) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 981877083783921704) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1062972117002059788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 7231925392399170682888) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 878307492936286266) (lf 8560235107285029503032) (lf 12550627475)) (node (lf 1564847) (lf 1117009263874179116) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1004418176765280294) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 8707664920497642422284) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 8117513229723985657876) (lf 2483200005)) (node (lf 1368103) (lf 7896071233846752313360) (lf 1368103) (lf 1368103)) (node (lf 59929625468941) (lf 1116998268757999680) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930605) (lf 122608834625596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217707533) (lf 3457383) (lf 882796790993616934) (lf 42334217707533)) (node (lf 59927477723173) (lf 85768350040092) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330785941) (lf 860280996443275272) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724918087124272316500) (lf 76974940848136) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046450943836164) (lf 1134996726765027356) (lf 13556940874) (lf 10182981046450943836164)) (node (lf 1405189058732695592) (lf 8855419032465845207080) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 53332555702301) (lf 1004403881905946644) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606910172) (lf 8117450172732132589576) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280084) (lf 1135014321366990912) (lf 990902974870536252) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 7822257252446690033710) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 105014769909802) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 8560172032700990390284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 107763145932836) (lf 4764803079)) (node (lf 1384489) (lf 756690502258327580) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 981902372551442508) (lf 16040714439) (lf 16040714439)) (node (lf 7584211051) (lf 1062957271447494724) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 3506545) (lf 990885382684377130) (lf 5301739535)) (node (lf 1466419) (lf 1134992876326617116) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 1004423672310235144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 7231790284410349322248) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 117658683621420) (lf 1062947375842558002) (lf 5838659603)) (node (lf 16711622825) (lf 100060658843692) (lf 16711622825) (lf 16711622825)) (node (lf 138553297895580) (lf 1062972117538930708) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105583) (lf 6567707499954620760076) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 1135023667417153620) (lf 8707809066472044118084) (lf 221199)) (node (lf 47834057990151) (lf 7600923349557583544374) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 14966931530) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 1062926485658894348) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548869) (lf 3260715) (lf 111060607123476) (lf 548869)) (node (lf 4362346525) (lf 702640713149677584) (lf 1062964968565866578) (lf 4362346525)) (node (lf 1908873) (lf 9298086856935755857978) (lf 1908873) (lf 1908873)) (node (lf 15638241449) (lf 891817741525762098) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520455) (lf 3211609) (lf 990882084149493796) (lf 11342520455)) (node (lf 128105521160357) (lf 85768349777948) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605361361107) (lf 963886874932985940) (lf 133605361361107) (lf 133605361361107)) (node (lf 1657395039200723048) (lf 1004423676739420234) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971768328) (lf 3473791) (lf 120958627840056) (lf 1224996691971768328)) (node (lf 11946721428) (lf 7822257249148155150376) (lf 11946721428) (lf 11946721428)) (node (lf 104576584825608357357895706) (lf 882782499154460684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754200363192) (lf 97865662087176) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 101165137297544) (lf 95668451147822) (lf 945857082320977976) (lf 101165137297544)) (node (lf 68723839311917) (lf 116553870311468) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876163) (lf 1044940127917113380) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 9395732492) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3326265) (lf 81371645575188) (lf 1335435)) (node (lf 1368227) (lf 954842291477250064) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 7822347334334842257472) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 1004411580903374904) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3408225) (lf 97867675353126) (lf 11476787339)) (node (lf 837765199679471754) (lf 9297996768450533867548) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158293) (lf 9298276025712291807322) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 1062970471157170268) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 89620667007004) (lf 129755526299716) (lf 14161191059)) (node (lf 135801968418967) (lf 1134999473396219944) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057755) (lf 738671709124853780) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 8117369107938839773192) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 105558217064483) (lf 1062950674914705464) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 1117010363385823276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 12819185706) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 8707854076080038838292) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 963849490866470928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285601153036) (lf 954876376337989708) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824881924623630630956) (lf 129749620613180) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86321394720907) (lf 3309929) (lf 107763548586026) (lf 86321394720907)) (node (lf 11068532865973856059404) (lf 7822347314543632957468) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 990909030104334484) (lf 860285394489851912) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 7231754255613330292744) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 954870334661230632) (lf 14093811794) (lf 14295408787)) (node (lf 16711622839) (lf 1134999473396383784) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 891817739512496148) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105000063196) (lf 891787500795248648) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88521223348365) (lf 13087014988) (lf 1044956066809086012) (lf 88521223348365)) (node (lf 1613893) (lf 963865983540887598) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 14966784056) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8560181039900245147660) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 120957285662756) (lf 11208302727)) (node (lf 31338833174537) (lf 7600815248872875294748) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695889) (lf 1117012562409111628) (lf 1695889) (lf 1695889)) (node (lf 7449927759) (lf 909835982755938374) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745239183) (lf 3228021) (lf 945849388021465130) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 837761893560320040) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 1062924286098661384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147497) (lf 666607519426314248) (lf 8121147497) (lf 8121147497))) (node (node (lf 1499287) (lf 10939531308) (lf 7748524321546269409330) (lf 1499287)) (node (lf 67623924949035) (lf 1116992771199516716) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 1004396186398179364) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 8559955859918876213260) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 1117010368419266646) (lf 8707908145663846449220) (lf 1319067)) (node (lf 12027736550504384708614) (lf 1116992771199696950) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 14764728412) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 8560027921910960783380) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3506477) (lf 129752305074196) (lf 155659)) (node (lf 6510092321) (lf 6715371526736136437776) (lf 6510092321) (lf 6510092321)) (node (lf 58829174317131) (lf 9150566947541339553850) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150666052579048063144) (lf 945853784658690098) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342585993) (lf 3359067) (lf 8117459195324550135844) (lf 11342585993)) (node (lf 1044928033423917192) (lf 783712102170083356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929188018558074372242) (lf 9150566961834990714964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194345) (lf 1062972121162809418) (lf 16175194345) (lf 16175194345))) (node (node (lf 720655664502898824) (lf 878294295977984016) (lf 13153894460) (lf 720655664502898824)) (node (lf 30239992635415) (lf 7822284270745919422504) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139083) (lf 909804096918732812) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332411) (lf 108860778528776) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 1116999921649516590) (lf 7748515317645549535288) (lf 3959660571)) (node (lf 1564735) (lf 131948912148524) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 105014367256612) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 115458116829196) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3522875) (lf 8560172037099036901396) (lf 1089541)) (node (lf 55528357437477) (lf 1134986279256424464) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928551710789) (lf 8043735284817523802176) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 1004423675531460664) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3514795) (lf 108862791794726) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 8043645193033766928412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852433477) (lf 108864469721158) (lf 7852433477) (lf 7852433477)) (node (lf 16309182643) (lf 1062977062656868447) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 120959567364166) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 954855486422417448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 1004396185324437524) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 828737102253850632) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537319477269) (lf 927848738507571264) (lf 990899676335603772) (lf 33537319477269)) (node (lf 1153027620231119008) (lf 1135026961187029036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 122606955495466) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 909804095509331980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 127005875314855) (lf 7896134284241535614992) (lf 127005875314855) (lf 127005875314855)) (node (lf 43435743043599) (lf 1117005965339246668) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091621) (lf 1004411581708681284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79174300680324) (lf 3260781) (lf 129753781469226) (lf 79174300680324)) (node (lf 11142328850567594852366) (lf 954848889352650780) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 891817738707189768) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 8117197971152999383048) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295474325) (lf 1134999476013858856) (lf 129757942218856) (lf 14295474325)) (node (lf 12953526441) (lf 864786790262095916) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 1004413777510744084) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056863) (lf 945830696323792904) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 963883583041880142) (lf 127551134302268) (lf 8117288054694580748428)) (node (lf 11953940561512599404548) (lf 7896161322331974303790) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 1826876) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 8707773006888699510796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 7305712384087305895972) (lf 13355901063)) (node (lf 57728185999397) (lf 756690505747988508) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 1117024657037197388) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3252619) (lf 101167015591986) (lf 11745222791)) (node (lf 16308953267) (lf 954855485616783400) (lf 16308953267) (lf 16308953267)) (node (lf 8120967253) (lf 738667311078342668) (lf 8120967253) (lf 8120967253)) (node (lf 66528306077753) (lf 6789140484234552836104) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 138549404860460) (lf 8117477217419641045042) (lf 12282159239)) (node (lf 855786745484361882) (lf 102261024309292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 14966620196) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 7231862344203410636812) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 1135026963804553306) (lf 8117513257211776352326) (lf 1826977)) (node (lf 15503909063) (lf 9150539923744552026166) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044900) (lf 15571083368) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195173) (lf 6567806583544469602324) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 7453286327881157722132) (lf 1138821)) (node (lf 1319057) (lf 756683908678221840) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 927847081589702720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960523) (lf 1062972119552196658) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885787659) (lf 3490139) (lf 909817292467552292) (lf 2885787659)) (node (lf 32438747504683) (lf 819740899189112860) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241820755) (lf 9298276022413756923988) (lf 6241820755) (lf 6241820755)) (node (lf 17248952553) (lf 1044950575089516626) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422724115) (lf 878307490117713936) (lf 15570108476) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 9298023796645367906344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 990868890211549196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 127552476479496) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 963877534855512118) (lf 8117459206319666413624) (lf 10537361555)) (node (lf 516143) (lf 1080977167783411756) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1004403883113906214) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 9396191244) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 7748542319452104507412) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 9150404794865009737744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551710733) (lf 9298113881832055013440) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 122607895478328) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42332338626571) (lf 3228003) (lf 129753513033766) (lf 42332338626571)) (node (lf 33538124898317) (lf 927827290380402716) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 630578720997998600) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 5460866824533992112136) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243008891726479364) (lf 954870333855924252) (lf 115462277578826) (lf 1243008891726479364)) (node (lf 66524816023607) (lf 963862685677174824) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767885) (lf 801722101760671764) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672658288700) (lf 990866690986704904) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 107215269396544) (lf 909835981346619452) (lf 51131384569877)) (node (lf 565315) (lf 1117024657037197356) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 891806191083634730) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 7305793435686459179020) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 765702104391434276) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 963849491537641488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920488879339913230) (lf 116554675683404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554573168874) (lf 990899676537126980) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1171471) (lf 3375473) (lf 828755797709619242) (lf 1171471)) (node (lf 1071961176664260774) (lf 981870487116922908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839052823) (lf 945860934235734024) (lf 5839052823) (lf 5839052823)) (node (lf 16577880247) (lf 6051198663690790535176) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 105564055535660) (lf 8707691962986127622194) (lf 10537312389)) (node (lf 16711622825) (lf 1116988373152940076) (lf 16711622825) (lf 16711622825)) (node (lf 138553297944788) (lf 1044940126843371540) (lf 138553297944788) (lf 138553297944788)) (node (lf 909407) (lf 1062924286635638792) (lf 909407) (lf 909407))) (node (node (lf 990879889489035404) (lf 981901280086278228) (lf 891820486144081988) (lf 990879889489035404)) (node (lf 14295801989) (lf 9150539919346505515054) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 13289119814) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 8560280119092047478796) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188959098322862084) (lf 3539279) (lf 8560090981101837107236) (lf 1188959098322862084)) (node (lf 10920940896786378440712) (lf 783712100156801052) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 50033618214931) (lf 9150539936938691559502) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 1044943972181205062) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3219847) (lf 120958225186866) (lf 1187857)) (node (lf 12416606373) (lf 1080956277062205480) (lf 12416606373) (lf 12416606373)) (node (lf 189124053745748) (lf 9396019212) (lf 189124053745748) (lf 189124053745748)) (node (lf 113643749955258445950943288) (lf 6789149491433807593480) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416376981) (lf 878307492130979886) (lf 8560235103986494619698) (lf 12416376981)) (node (lf 9224227823600260169882) (lf 927847081589604396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 882795693293994020) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 738667312487628812) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 138551552344160) (lf 1062958371496099910) (lf 1826971)) (node (lf 15637995717) (lf 864793388137316410) (lf 15637995717) (lf 15637995717)) (node (lf 13282196226605860044840) (lf 1564788) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326245) (lf 7748398204264028389396) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 9932603412) (lf 90117)) (node (lf 1826959) (lf 7084252365015470014480) (lf 1062960570519355466) (lf 1826959)) (node (lf 1908933) (lf 9298023806540972556346) (lf 1908933) (lf 1908933)) (node (lf 15638257833) (lf 122607492366386) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731907719) (lf 3342675) (lf 8707691955289546227748) (lf 9731907719)) (node (lf 128105521160359) (lf 954848888547016732) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 1135020364117311566) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323242088) (lf 122608835002438) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224988445433233416) (lf 3359103) (lf 107764488110136) (lf 1224988445433233416)) (node (lf 12349489316) (lf 819747496258879528) (lf 12349489316) (lf 12349489316)) (node (lf 50033349713947) (lf 1004403881369075724) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754200477880) (lf 8117333079141820743688) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 828750302433935496) (lf 954858789453594670) (lf 8707908135768241799218) (lf 828750302433935496)) (node (lf 68723570860077) (lf 1116998268757737516) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 945860936114782244) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 7305676342096147333132) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204359) (lf 3424567) (lf 8560117993903508357140) (lf 1204359)) (node (lf 352291) (lf 864770297587662864) (lf 352291) (lf 352291)) (node (lf 129206509461643) (lf 1080969471202000960) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 882806688410271800) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3293533) (lf 1062939679798427684) (lf 10403029131)) (node (lf 129205167055019) (lf 7822257242551085383708) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 1080983764853325914) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 115461539659858) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 1116999919636250640) (lf 115461874925636) (lf 10134659219)) (node (lf 101717107859607) (lf 92365419806760) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 105012756643852) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 7305712368694143107080) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 954870335869190202) (lf 945857084602859576) (lf 14698111123)) (node (lf 1581121) (lf 1135023662652096556) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1004423674323501094) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 7231952416195958210572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 8560235087493820203028) (lf 4630683653)) (node (lf 30239724216359) (lf 864770299735310352) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285601153092) (lf 1135012667535917120) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 122609103093820) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217805837) (lf 3178857) (lf 891803990382575654) (lf 42334217805837)) (node (lf 59926403915789) (lf 1080949679992700956) (lf 59926403915789) (lf 59926403915789)) (node (lf 117112149942421) (lf 12818907144) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798484) (lf 6567671468958578475016) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1243039678521843716) (lf 92361929850915) (lf 120960372670546) (lf 1243039678521843716)) (node (lf 12953526455) (lf 9298140890235679752232) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 122605479100436) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946156) (lf 8707745983091911983112) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 85837127663781805736280076) (lf 113262784528460) (lf 1044946171204288572) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 864786791067549742) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 122606955954218) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8707745985290935238668) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 108862657576996) (lf 4765048839)) (node (lf 31338833174565) (lf 6420223628153316507676) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893165199) (lf 117654187327564) (lf 13893165199) (lf 13893165199)) (node (lf 7584211023) (lf 1062972120760156228) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3539313) (lf 1044928579018129450) (lf 5301985295)) (node (lf 63225878437907) (lf 9298275991627431346204) (lf 63225878437907) (lf 63225878437907)) (node (lf 999917328870719638) (lf 1044940126038065160) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 7748299118475156291592) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 117660831105068) (lf 8560172053591711318066) (lf 5838921751)) (node (lf 1531963) (lf 954863182198259756) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 122605479559188) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 7231790286609372577804) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 981902379597906006) (lf 945863681672626244) (lf 188431)) (node (lf 12027736550504854511682) (lf 7822284278442500816950) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 14094426194) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 90169885884436) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 115458653700116) (lf 90119)) (node (lf 6509830173) (lf 9150287701274697891856) (lf 1044956067614490716) (lf 6509830173)) (node (lf 127556637982856) (lf 7896161328929044070458) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712081641) (lf 1004411580500721714) (lf 16712081641) (lf 16712081641))) (node (node (lf 11342520453) (lf 3277145) (lf 8560172045895129923620) (lf 11342520453)) (node (lf 128104447385737) (lf 1080949679992438812) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410819158163) (lf 9150548947436481200212) (lf 120410819158163) (lf 120410819158163)) (node (lf 1657395039200706664) (lf 1044946171204460618) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956877) (lf 3506559) (lf 127555697705016) (lf 9731956877)) (node (lf 12349374612) (lf 8855274917277769089064) (lf 12349374612) (lf 12349374612)) (node (lf 121510733439179) (lf 1004410478438940684) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 101164197019656) (lf 2056315) (lf 2056315))) (node (node (lf 101165808402568) (lf 107214061436974) (lf 1044936275599523896) (lf 101165808402568)) (node (lf 68723839311901) (lf 117653516156972) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 1062954526426628132) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 107761535320076) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3359035) (lf 7453367392674450538516) (lf 1597579)) (node (lf 1400995) (lf 79171280011280) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 7896134310629814681664) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 1004413779926663224) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3440993) (lf 101166210285606) (lf 13624270987)) (node (lf 1053944579064422562) (lf 864776895462899740) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241820741) (lf 1117024657037197408) (lf 6241820741) (lf 6241820741)) (node (lf 16577880243) (lf 1062970465587028060) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 13154287684) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7896134297435675148328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1004393986301149204) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558125) (lf 8560090965708674318344) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 105564055633984) (lf 891820483057057852) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 1135024762163740716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 14966669354) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 828739305035202572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 91270471270436) (lf 11074084997)) (node (lf 100617059377319) (lf 79171280273424) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124504285601103884) (lf 963883575726948428) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016382146554406048989228) (lf 129757338239036) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321394720901) (lf 3342697) (lf 108863060230186) (lf 86321394720901)) (node (lf 1433647) (lf 9150512887853136592924) (lf 1433647) (lf 1433647)) (node (lf 120960574963860) (lf 105012487749640) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 963877533915988008) (lf 127558113624156) (lf 14295408787)) (node (lf 12953526455) (lf 9150666016837537234984) (lf 12953526455) (lf 12953526455)) (node (lf 68725718491165) (lf 891794096455729172) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754468831452) (lf 8707773004689676255240) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 121506840682637) (lf 136352529055820) (lf 1062970465587003452) (lf 121506840682637)) (node (lf 55531042086981) (lf 95663954690094) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 516156) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 8707754992490189996044) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 127554355527716) (lf 11208351879)) (node (lf 57728185999399) (lf 7822176177757792567324) (lf 57728185999399) (lf 57728185999399)) (node (lf 16174932113) (lf 1135026961187029068) (lf 16174932113) (lf 16174932113)) (node (lf 7449731119) (lf 1004413780866187334) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3277173) (lf 990885384295252010) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 864783491727196200) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510272597) (lf 105012488208392) (lf 6510272597) (lf 6510272597)) (node (lf 70926621122665) (lf 6125057697579801018376) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1761431) (lf 13087014956) (lf 8117459203021131530290) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 864793387331960876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 11006369828) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 8707529812508821061644) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 1135024766928781398) (lf 1044942873474957380) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 927841585239539766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 14967079004) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 91269397528596) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 9933062164) (lf 286739)) (node (lf 1319069) (lf 7084306408210998558736) (lf 1319069) (lf 1319069)) (node (lf 43435877294091) (lf 9298140900131284402234) (lf 43435877294091) (lf 43435877294091)) (node (lf 1925227) (lf 1004423675128807474) (lf 1925227) (lf 1925227))) (node (node (lf 1187977) (lf 3391835) (lf 8560181053094384680996) (lf 1187977)) (node (lf 1044936279962468488) (lf 7822203199355556839452) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206032956583854226) (lf 1117009263874277460) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419347177) (lf 111063493148746) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 89619861700624) (lf 13556596796) (lf 1204243)) (node (lf 65424633258023) (lf 864783493874843688) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 945860934504169484) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 111059801817096) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 1135002774548742190) (lf 8560172056890246201400) (lf 6107144219)) (node (lf 532543) (lf 136347495530540) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 122606553301028) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 120955675049996) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3178813) (lf 8707745989688981749780) (lf 872488965)) (node (lf 10773348923201055662114) (lf 7822203192758487072784) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 42336231399437) (lf 954868680561950784) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1044940129259290680) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 115459861659686) (lf 7453250302387237781643)) (node (lf 33538124898341) (lf 864776896805077020) (lf 33538124898341) (lf 33538124898341)) (node (lf 5704818709) (lf 122609640030271) (lf 5704818709) (lf 5704818709)) (node (lf 1126035163082014898) (lf 127556167565416) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161436819) (lf 878307490923020316) (lf 127556637229126) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8855392010868080934952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 12819005460) (lf 68725718605901) (lf 68725718605901)) (node (lf 68726792364093) (lf 8560117987306438590472) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537319477261) (lf 954870336271843392) (lf 1044942872669356092) (lf 33537319477261)) (node (lf 140750441922720) (lf 131948912312364) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852564517) (lf 882798991828877354) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 945832893065166860) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 93469494558756) (lf 13221601413)) (node (lf 100617059360903) (lf 927820694518611984) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339946054) (lf 1135020364117164108) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135039063399416036) (lf 909834883244310596) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798154) (lf 3309933) (lf 11409457194) (lf 85771571798154)) (node (lf 11142328850567594819598) (lf 8855392004271011168284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839151175) (lf 891787499385962504) (lf 5839151175) (lf 5839151175)) (node (lf 16712130775) (lf 8559919828922833928200) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220741) (lf 95668450738220) (lf 15570206824) (lf 1220741)) (node (lf 1581241) (lf 95662612267052) (lf 1581241) (lf 1581241)) (node (lf 121510733455517) (lf 1004418175557320724) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 8560280116893024223240) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084564) (lf 113262784675918) (lf 129750157590588) (lf 990879889489084564)) (node (lf 11953940565910645915652) (lf 8043735274921919152174) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118569510) (lf 13154902084) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195157) (lf 909804098328018956) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 7453286336677250744356) (lf 13356032135)) (node (lf 57727112224777) (lf 8855193845887406506012) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 1135043453861691468) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 990900776048754758) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3449251) (lf 11945869362) (lf 13892706439)) (node (lf 12550824083) (lf 963862685005742120) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956272724) (lf 1004393985764278284) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131065) (lf 7231862342004387381256) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642887) (lf 819750800632234030) (lf 8560199075189475590194) (lf 14429642887)) (node (lf 1126004372998078634) (lf 1116994970222805036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450695200) (lf 860285396368900132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 7305649320498383061004) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 131954482479200) (lf 8560235114981610897478) (lf 1269911)) (node (lf 14430036103) (lf 9298113876334496874550) (lf 14430036103) (lf 14430036103)) (node (lf 108807751488355205487820840) (lf 15839256684) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227941) (lf 7231889370199221420052) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 7748434233061047418900) (lf 1204357)) (node (lf 1581217) (lf 8855193839290336739344) (lf 1581217) (lf 1581217)) (node (lf 99740291179273090748661770) (lf 954868679756578880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266891) (lf 105015306780722) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033271307) (lf 3539291) (lf 8560235096289913225252) (lf 5033271307)) (node (lf 90068884532267570048622626) (lf 7822239228152575868956) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5704933445) (lf 981902372954128470) (lf 5704933445) (lf 5704933445)) (node (lf 1153054011731837160) (lf 1044950569250971730) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570207763) (lf 107212048007184) (lf 15838576700) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 927833887450169384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 1004423672578670604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 129751499767816) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 107214598307894) (lf 8707773031077955321912) (lf 10537361547)) (node (lf 1581247) (lf 963886874261880876) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 1004410480183771174) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 7305712370893166362636) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8117477200926966628372) (lf 1409392645)) (node (lf 11342749829) (lf 9150422809263519252496) (lf 11342749829) (lf 11342749829)) (node (lf 59929625468997) (lf 963875879816708160) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478797) (lf 107758515421244) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 15944059559941) (lf 3260771) (lf 11141021734) (lf 15944059559941)) (node (lf 59927477723179) (lf 954848888547278876) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045589) (lf 666607518017028104) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 6051162634893771505672) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046450943836164) (lf 963877533110681628) (lf 120959835799626) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 8855401018067335692328) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 860285395295158292) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 1062924286098374664) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569869) (lf 1080971125838446656) (lf 1044943972181000252) (lf 51131384569869)) (node (lf 581699) (lf 1135039055815114796) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1004418177033715754) (lf 15638241445) (lf 15638241445)) (node (lf 3260681) (lf 7453367388276404027404) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 97867541135396) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 981863890047156240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198023) (lf 1080980466318344268) (lf 13893198023) (lf 13893198023)) (node (lf 138554371817700) (lf 1004423676336767044) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1140973579) (lf 3441009) (lf 882798990016872490) (lf 1140973579)) (node (lf 1071961176664260750) (lf 9150566931048665137180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 945830694914506760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 81372987424776) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 107215269134380) (lf 891810587452342322) (lf 14295474325)) (node (lf 2039993) (lf 1135002771930857516) (lf 2039993) (lf 2039993)) (node (lf 121510666338460) (lf 1044916484390510612) (lf 121510666338460) (lf 121510666338460)) (node (lf 115457138689183988937637950) (lf 6051198665889813790732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 116561319559252) (lf 7748542345840383574084) (lf 270363)) (node (lf 15369543813) (lf 9298113871936450363438) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 14966898758) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 8707854071681992327180) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061023700435124228) (lf 3162451) (lf 801730901410463780) (lf 9740061023700435124228)) (node (lf 101716168335525) (lf 819740897712635932) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438020456222141603906) (lf 963883576398102606) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 1062958376529264710) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 3375485) (lf 127555295051826) (lf 9346855575561)) (node (lf 12416606357) (lf 1116985074618040360) (lf 12416606357) (lf 12416606357)) (node (lf 189124053827670) (lf 14966423564) (lf 189124053827670) (lf 189124053827670)) (node (lf 136905775456441) (lf 747672308961034248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376969) (lf 95668450983982) (lf 8707809056576439468082) (lf 12416376969)) (node (lf 35738222026797) (lf 954868679756480556) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 1004410480049553444) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 91268860657676) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 1135043453861691459) (lf 8560235117180634153034) (lf 1237135)) (node (lf 13356277897) (lf 7600923351756606799930) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860028456) (lf 950367) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162407) (lf 8117333085738890510356) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 107762072190996) (lf 155653)) (node (lf 8191210140627507527822) (lf 702640711807500304) (lf 8560280157574954451026) (lf 8191210140627507527822)) (node (lf 1613961) (lf 1116994970222952506) (lf 1613961) (lf 1613961)) (node (lf 16175145189) (lf 882803389875388466) (lf 16175145189) (lf 16175145189))) (node (node (lf 11342520455) (lf 3424599) (lf 828752499174735908) (lf 11342520455)) (node (lf 128104447402121) (lf 963856087935975452) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092925651) (lf 9298276019115222040654) (lf 133605092925651) (lf 133605092925651)) (node (lf 1657386792662171752) (lf 1004418179181199434) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784716) (lf 3383707) (lf 108863999754296) (lf 1224996691971784716)) (node (lf 12349489300) (lf 7822239234749645635624) (lf 12349489300) (lf 12349489300)) (node (lf 104575551798932480008470554) (lf 76972189777932) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905708339384) (lf 8707628889501600137224) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 87970997764232) (lf 954870335063883822) (lf 1044932977870307378) (lf 87970997764232)) (node (lf 68723570860061) (lf 1135012667535654956) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1004418176631062564) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 7748398199865981878284) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597575) (lf 3522871) (lf 882786895388966932) (lf 1597575)) (node (lf 417827) (lf 79169937834000) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 1116998268757835840) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 1004410481391730744) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3318163) (lf 93469628776486) (lf 11476770955)) (node (lf 129204361715851) (lf 837755299040804892) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135158341) (lf 1117012562409160794) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 122609640308818) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 756694358065217564) (lf 120959433146436) (lf 10403094675)) (node (lf 135802102669479) (lf 1080956277062467624) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 122604942688268) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 7453286321284087955464) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 963877535123947578) (lf 8707908139066776682552) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 117654187327532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 1062972118746890278) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 7453313345080875483148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 8707809040083765051412) (lf 4630814725)) (node (lf 30239321546759) (lf 9150449830861283524624) (lf 30239321546759) (lf 30239321546759)) (node (lf 12249052438445024641036) (lf 9150666030031676768320) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792233005) (lf 122609640030268) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 101166478721066) (lf 81000834017446539126980612)) (node (lf 59927477723149) (lf 1116978477548535836) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510330671253) (lf 9127583752) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936103172250566740) (lf 6789032397843495747592) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537312403) (lf 92369915838504) (lf 127557442535506) (lf 10537312403)) (node (lf 12416639145) (lf 1080956277062631464) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556749) (lf 882786897200971796) (lf 68725718556749) (lf 68725718556749)) (node (lf 140754468946140) (lf 882780301540491272) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 86322065875085) (lf 116561319460940) (lf 1044950569250865212) (lf 86322065875085)) (node (lf 1663171) (lf 7822284274044454305838) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 12819251250) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 882782500563746828) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 111061680865316) (lf 9597689991)) (node (lf 22542605918217) (lf 7084306414808068325404) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 1117010363385823308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 107764958265412) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3178869) (lf 7453367404769078444074) (lf 9731956875)) (node (lf 11289668611578869858322) (lf 783718697226567720) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108007568553951382) (lf 1044909887320743944) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393833) (lf 8117233999950018412552) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237139) (lf 119857706909740) (lf 8707746006181656166450) (lf 1237139)) (node (lf 33539064487979) (lf 100062001020972) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1004393987374891044) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 7305577262904345001996) (lf 2105535) (lf 2105535))) (node (node (lf 778255) (lf 117660831187030) (lf 8560280149878373056580) (lf 778255)) (node (lf 12027664488512300269574) (lf 864791190456238134) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 14966997074) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 6567779561946705330196) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 120956211920916) (lf 155655)) (node (lf 4362346513) (lf 9297861653864642740240) (lf 1062977063193772136) (lf 4362346513)) (node (lf 1663051) (lf 9298113878533520130106) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 945853783786119218) (lf 16175145129) (lf 16175145129))) (node (node (lf 1122437) (lf 3293529) (lf 8707745998485074772004) (lf 1122437)) (node (lf 828755251310133384) (lf 1116978477548273692) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929206034056162730178) (lf 9298122900026426048596) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107241) (lf 1062960575552520266) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940489) (lf 3539327) (lf 129754720993336) (lf 9731940489)) (node (lf 1499191) (lf 9150422822457658785832) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 891789698409218060) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 9127297032) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165808386184) (lf 1080959579020197934) (lf 101162854875192) (lf 101165808386184)) (node (lf 68723570745373) (lf 119852807847980) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 1062939679261450276) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 108861046964236) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3391803) (lf 7748515297854340235284) (lf 1597587)) (node (lf 1466531) (lf 1080943082922672144) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 9298086860234290741312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 945860937456959544) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3473761) (lf 11140562982) (lf 11476885643)) (node (lf 1053937981793255562) (lf 7822284264148849655836) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852499029) (lf 1135043453861691488) (lf 7852499029) (lf 7852499029)) (node (lf 16846315731) (lf 1062972122370768988) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 111063962566726) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 927833888658145320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294605) (lf 860280997248581652) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366109) (lf 8707664918298619166728) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 105558217089088) (lf 909834881834975292) (lf 1286173)) (node (lf 11806492703664705568800) (lf 119853210615852) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 860285396771553322) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 882782497342455820) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 96218610196615) (lf 1116971880478769168) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 981897974504865868) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 14966227004) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 702640716170477700) (lf 3178861) (lf 120957688315946) (lf 702640716170477700)) (node (lf 25841409253391) (lf 7896161312436369653788) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112082825364) (lf 882780300131205128) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986667575) (lf 7453115184498247565320) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 92369916264488) (lf 129757136912476) (lf 10537312389)) (node (lf 12416639145) (lf 9298239969427482083368) (lf 12416639145) (lf 12416639145)) (node (lf 105181121531399715726983244) (lf 1004411578487455764) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056891) (lf 909801899304763400) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 138549404860492) (lf 120954064437308) (lf 121506572181645)) (node (lf 11953940565911115702338) (lf 1116988373153185838) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449927751) (lf 1564732) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 7748542315054057996300) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 129753378816036) (lf 13355835527)) (node (lf 57727112241161) (lf 7895963154052764991516) (lf 57727112241161) (lf 57727112241161)) (node (lf 1974417) (lf 136347495694412) (lf 1974417) (lf 1974417)) (node (lf 16175194347) (lf 945864786217418822) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3309941) (lf 1044928579823796266) (lf 11745222795)) (node (lf 12550856883) (lf 92364077367336) (lf 12550856883) (lf 12550856883)) (node (lf 8120885333) (lf 122604674252808) (lf 8120885333) (lf 8120885333)) (node (lf 8658034805) (lf 90169080578056) (lf 8658034805) (lf 8658034805))) (node (node (lf 12282159251) (lf 136350381572140) (lf 8560181060790966075442) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 102259682132012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 12819136548) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 90169349013516) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 119859854442586) (lf 1062957271984472132) (lf 1319055)) (node (lf 14430101703) (lf 954863183003811894) (lf 14430101703) (lf 14430101703)) (node (lf 66527500754985) (lf 15570821224) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522847) (lf 8560036929110215540756) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 7231925398996240449556) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 756683907336044560) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 1135009369001033786) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 1044940128856637490) (lf 7315742795) (lf 7315742795))) (node (node (lf 1384585) (lf 3440987) (lf 891802893958037540) (lf 1384585)) (node (lf 1044936279962452104) (lf 783712103512260636) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8929206034056095482002) (lf 1135023662652194900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175177961) (lf 122609103437898) (lf 16175177961) (lf 16175177961))) (node (node (lf 1543675923) (lf 878301992559493136) (lf 14093533244) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 8855301938875533361192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 115457848393736) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 878307492667850806) (lf 8707746009480191049784) (lf 3959644179)) (node (lf 516155) (lf 138546787221548) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 12819152934) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 127552744914956) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 882786898610257940) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7084369458605781860368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59929625469003) (lf 8855392024062220468288) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 1062954527768805432) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3162467) (lf 120957419880486) (lf 1155085)) (node (lf 24741897609229) (lf 9150449837458353291292) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852433429) (lf 14966227007) (lf 7852433429) (lf 7852433429)) (node (lf 66528306159701) (lf 129755190820972) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 89620667269148) (lf 129755660517446) (lf 1220629)) (node (lf 1515577) (lf 9150539916047970631720) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 9932890132) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 8707691939896383438856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 963877535526600768) (lf 1062957271447273532) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 136347495694380) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 1004410480452206634) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 990868890009960460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 7453250307880231714852) (lf 11074183301)) (node (lf 127005338427527) (lf 9150539902853831098384) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322848423038629232654) (lf 963886874261880908) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135039063399416036) (lf 1004413780731969604) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771370446980) (lf 3342701) (lf 8560090984400371990570) (lf 85771370446980)) (node (lf 131403384971431) (lf 9150539909450900865052) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839151127) (lf 1004411577682149384) (lf 5839151127) (lf 5839151127)) (node (lf 16712130743) (lf 8707493781512778776584) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 100066497314860) (lf 15838642284) (lf 14295408773)) (node (lf 16711688377) (lf 954858784151683116) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 990873288258060308) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 8707854069482969071624) (lf 1007727) (lf 1007727))) (node (node (lf 990879889489084556) (lf 1117005970372755534) (lf 7453376426261984362564) (lf 990879889489084556)) (node (lf 97926681115943859833552900) (lf 954858784957300782) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 13154115652) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 8560235083095773691916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3457359) (lf 7748434241857140441124) (lf 1122313)) (node (lf 57728185999369) (lf 9150341751067296202780) (lf 57728185999369) (lf 57728185999369)) (node (lf 63227757764691) (lf 7896161339924160348238) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040943791) (lf 1004423676470984774) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3539321) (lf 107764085456946) (lf 13892968591)) (node (lf 16308986035) (lf 981877083783659560) (lf 16308986035) (lf 16308986035)) (node (lf 189122443133012) (lf 765688908842614796) (lf 189122443133012) (lf 189122443133012)) (node (lf 8658034793) (lf 8560027915313891016712) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429905047) (lf 837765199141748782) (lf 909824989048946738) (lf 14429905047)) (node (lf 1126004372998078618) (lf 1135009369000722476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843877) (lf 1004400584444756004) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 7748371178268217606156) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 136352529055840) (lf 8560280150977884684358) (lf 1269903)) (node (lf 8486466157489704943750) (lf 9150566945342316298294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 15838576735) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260709) (lf 7305676346494193844244) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 8117369114535909539860) (lf 1335429)) (node (lf 12953329809) (lf 9150341744470226436112) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 963875879145537600) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266859) (lf 122607492825138) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885902347) (lf 3178845) (lf 8560280132286187012132) (lf 2885902347)) (node (lf 90068884478223274941366282) (lf 9150404801462079504412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852433491) (lf 9150566962934502342742) (lf 7852433491) (lf 7852433491)) (node (lf 1990771) (lf 1062964973599031378) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 954870333050617872) (lf 950332) (lf 3422740499)) (node (lf 101717107957927) (lf 954855485617045544) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1044912086343999500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 9127755784) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 1135007172595253302) (lf 909828287583830072) (lf 12550643867)) (node (lf 1564859) (lf 116554675683372) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1004411579695415334) (lf 1990819) (lf 1990819)) (node (lf 1157563659344281792) (lf 7748434228663000907788) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 8560199058696801173524) (lf 2483134469)) (node (lf 15369314469) (lf 864770298393133072) (lf 15369314469) (lf 15369314469)) (node (lf 51132458639373) (lf 8855401031261475225664) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792478765) (lf 122608700391484) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740957921293) (lf 3309923) (lf 7231952430489609371686) (lf 24740957921293)) (node (lf 59926403964941) (lf 963856087936237596) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 860277697908342792) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681444) (lf 6124949611188743929864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243039678521843730) (lf 107212853477404) (lf 127556905664586) (lf 1243039678521843730)) (node (lf 66524816023593) (lf 9150548923247225389096) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767837) (lf 801722103908155412) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 7453367386077380771848) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 1116999922857476160) (lf 108859436351548) (lf 85835946946058649289785356)) (node (lf 614467) (lf 1135043453861691436) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1004423674591936554) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 7748515293456293724172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3342663) (lf 101166076067876) (lf 1105927)) (node (lf 8486322021408760414342) (lf 1116971880478933008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714443) (lf 1117009263874179148) (lf 16040714443) (lf 16040714443)) (node (lf 138554573168868) (lf 1044942878508122180) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1140973575) (lf 3457393) (lf 891806189405831210) (lf 1140973575)) (node (lf 1071961176664227982) (lf 9298140883638609985564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 990896930509520904) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 6567707497755597504520) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 10939367468) (lf 990889780730888242) (lf 1237015)) (node (lf 12953526441) (lf 837769590141796396) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703452) (lf 1062954525352886292) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105595) (lf 6272559594774731063308) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 1080980471888609364) (lf 909834884653596740) (lf 270351)) (node (lf 1026937276495052932) (lf 9150666020136072118318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 13557555274) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 8707908114877520871436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188972292462395396) (lf 3195219) (lf 828752495416639524) (lf 1188972292462395396)) (node (lf 92919941079177) (lf 864776894657429532) (lf 92919941079177) (lf 92919941079177)) (node (lf 102157552558725185994768402) (lf 9150548944137946316878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 1062958370959122502) (lf 1974385) (lf 1974385))) (node (node (lf 18143082815497) (lf 3391869) (lf 129754318340146) (lf 18143082815497)) (node (lf 12013838485) (lf 1134999473395957800) (lf 12013838485) (lf 12013838485)) (node (lf 189124053827668) (lf 801717705861644300) (lf 189124053827668) (lf 189124053827668)) (node (lf 141303956185273) (lf 8560036922513145774088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805747849) (lf 107214061273134) (lf 945853786067976242) (lf 10805747849)) (node (lf 35738222026781) (lf 963875879145439276) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 891817740586237988) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 6789149493632830849036) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 1135043458626453624) (lf 8707809069770579001418) (lf 1564823)) (node (lf 1908935) (lf 7822284280641524072506) (lf 1908935) (lf 1908935)) (node (lf 136905372803303) (lf 1826932) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 8560054943508725055508) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 108861583835156) (lf 286725)) (node (lf 2214830097) (lf 7822122127965194256400) (lf 990907374527807570) (lf 2214830097)) (node (lf 15637979273) (lf 1135009369000869946) (lf 15637979273) (lf 15637979273)) (node (lf 16712016101) (lf 1004410480989077554) (lf 16712016101) (lf 16712016101))) (node (node (lf 1122439) (lf 3178841) (lf 909817289648865316) (lf 1122439)) (node (lf 101716168319113) (lf 981870486713892892) (lf 101716168319113) (lf 101716168319113)) (node (lf 118211795902611) (lf 8043744303011894837332) (lf 118211795902611) (lf 118211795902611)) (node (lf 1657395039200723052) (lf 990902975072010314) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784712) (lf 3408255) (lf 111063023042616) (lf 1224996691971784712)) (node (lf 101167016476820) (lf 819747497601056808) (lf 101167016476820) (lf 101167016476820)) (node (lf 104576584825608357357961242) (lf 122604942229516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186360) (lf 765686711228645384) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165808402580) (lf 981880387217866798) (lf 882806686598266936) (lf 101165808402580)) (node (lf 35738221912093) (lf 113254932774956) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990885) (lf 1004423674189283364) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 101164465455116) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204363) (lf 3277113) (lf 1062930883168141332) (lf 1204363)) (node (lf 1351843) (lf 927820693310373904) (lf 1351843) (lf 1351843)) (node (lf 981897982089117834) (lf 1135012667535753280) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726059) (lf 891813887665029176) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3375457) (lf 765703200144965670) (lf 13624254603)) (node (lf 129205167022219) (lf 9150422815860589019164) (lf 129205167022219) (lf 129205167022219)) (node (lf 46734814781461) (lf 1135026961187078234) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 1044956066809110620) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 878294296783290396) (lf 127556503011396) (lf 12013707411)) (node (lf 135801968418983) (lf 1116985074618302504) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817037) (lf 860277698713649172) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 7748434226463977652232) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 107214866743354) (lf 1044936276405190712) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 1080981565829988396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 122606687518758) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 8560117989505461846028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 8560280123490093989908) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 954842291477512208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 9298276011418640646208) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016824881924623630630988) (lf 122610311200828) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000834017453136196747268) (lf 3260777) (lf 11408998442) (lf 81000834017453136196747268)) (node (lf 11068316684945203691532) (lf 1134992876326453276) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 120960574963908) (lf 14966390792) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023543) (lf 630578718649188360) (lf 2023543) (lf 2023543))) (node (node (lf 1220755) (lf 92363473387560) (lf 129756465823826) (lf 1220755)) (node (lf 1515703) (lf 1116985074618466344) (lf 1515703) (lf 1515703)) (node (lf 51132995575837) (lf 1004410478975811604) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609606910172) (lf 8707754990291166740488) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506572230797) (lf 117660831105100) (lf 115456506216508) (lf 121506572230797)) (node (lf 1728707) (lf 954858784151928878) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 12819300408) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 7453376395475658784780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 115459727441956) (lf 10134560903)) (node (lf 57727112241189) (lf 756690504405811228) (lf 57727112241189) (lf 57727112241189)) (node (lf 1974479) (lf 119853210615884) (lf 1974479) (lf 1974479)) (node (lf 7449960527) (lf 122608700784708) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956871) (lf 3195253) (lf 891806192492920874) (lf 9731956871)) (node (lf 11289920815357227327522) (lf 819747494782402600) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108007568553853078) (lf 1062954524547579912) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147509) (lf 8707529810309797806088) (lf 8121147509) (lf 8121147509))) (node (node (lf 1237127) (lf 6442811427) (lf 7453376416366379712562) (lf 1237127)) (node (lf 67624059232307) (lf 1080963973643681836) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 860280998322323492) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 1080981571400237142) (lf 990899677946413124) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 954863182198439990) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 14765514844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 7231862348601457147924) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548871) (lf 3391789) (lf 127553281785876) (lf 548871)) (node (lf 6509830161) (lf 756683905188560912) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 981886979791339578) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016041) (lf 945860937054306354) (lf 16712016041) (lf 16712016041))) (node (node (lf 11342520453) (lf 3342681) (lf 882795694703280164) (lf 11342520453)) (node (lf 1044936279962468516) (lf 1134992876326191132) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8043744303020015894674) (lf 981901273442500692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 1062960569982378058) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715085) (lf 107215269134371) (lf 12348981304) (lf 10805715085)) (node (lf 31339772796967) (lf 864783492532666408) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1004411577950584844) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 107761266884616) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1116988376039227438) (lf 7453367412465659838520) (lf 1269787)) (node (lf 11658900734477227884572) (lf 6443073580) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990887) (lf 1062972118612672548) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 111060070252556) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 8117450179329202356244) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1116971880478507024) (lf 1351717) (lf 1351717)) (node (lf 51132458688581) (lf 7896161332227578953792) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 1004418177973239864) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3490145) (lf 107763280150566) (lf 13624369291)) (node (lf 1053944578863022218) (lf 7896071240443822080028) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820693) (lf 9298276037806919712880) (lf 6241820693) (lf 6241820693)) (node (lf 16846315699) (lf 122610311397468) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 115462009143366) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7896161319033439420456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 765693306889125908) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 801715508247674888) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025429) (lf 107215269232704) (lf 945863679390810172) (lf 33537051025429)) (node (lf 106115624272032) (lf 1080983764853276716) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315693605) (lf 860288695306485802) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 891789696731414540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 747687702123823140) (lf 10000375941)) (node (lf 127005338443943) (lf 1134986279256686608) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197556295) (lf 113256140750924) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 891820484734795844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 702640716170477700) (lf 3244397) (lf 127554758180906) (lf 702640716170477700)) (node (lf 61026049810471) (lf 8043735265026314502172) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960574849172) (lf 1004410478170505224) (lf 120960574849172) (lf 120960574849172)) (node (lf 16712130803) (lf 7748263089678137262088) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286293) (lf 107213658783784) (lf 14764900444) (lf 1286293)) (node (lf 16711622839) (lf 9298275998224501112872) (lf 16711622839) (lf 16711622839)) (node (lf 105181121531399715726983196) (lf 909808494965243924) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056879) (lf 8707809033486695284744) (lf 1056879) (lf 1056879))) (node (node (lf 720662262378037388) (lf 954876383787122766) (lf 1062977062656868412) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 7822347324439237607470) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986798663) (lf 778300) (lf 7986798663) (lf 7986798663)) (node (lf 3391763) (lf 8117477196528920117260) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 11006804004) (lf 11208417415)) (node (lf 31338833158153) (lf 8043537106642709839900) (lf 31338833158153) (lf 31338833158153)) (node (lf 16107815056) (lf 138546787385420) (lf 16107815056) (lf 16107815056)) (node (lf 16175194343) (lf 945864779774967878) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3342709) (lf 1062942978333311018) (lf 13892706443)) (node (lf 12282388627) (lf 927833887449907240) (lf 12282388627) (lf 12282388627)) (node (lf 8120967255) (lf 666609717040283660) (lf 8120967255) (lf 8120967255)) (node (lf 8121131113) (lf 6567779555349635563528) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429642899) (lf 136352529055788) (lf 891810590539431986) (lf 14429642899)) (node (lf 138001260109995) (lf 954865381221548076) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 11006631972) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 6789140486433576091660) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 1117012567442522202) (lf 8707773038774536716358) (lf 1564833)) (node (lf 13893165191) (lf 8855392018564662329398) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 15570108511) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 93468420816916) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 7305712375291212873748) (lf 1106053)) (node (lf 12953329821) (lf 7822176171160722800656) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385855918146) (lf 9298276008120105762874) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 1062954527366152242) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3473755) (lf 8117477209723059650596) (lf 1138699)) (node (lf 1400875) (lf 7084369465202851627036) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (node (lf 17248952557) (lf 1004423677276291154) (lf 17248952557) (lf 17248952557))) (node (node (lf 1812111379) (lf 837759150552727568) (lf 14764703804) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 9150449844055423057960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407790235) (lf 1004418175020449804) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 120955406614536) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 954870335600754742) (lf 882806689819557944) (lf 6107389979)) (node (lf 516151) (lf 113256140750892) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 14966636582) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 129751768203276) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8560181044298291658772) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 7822239221555506102288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132458688525) (lf 9150539929242110165056) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930667) (lf 105015709433912) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15944059559947) (lf 3195235) (lf 127554489745446) (lf 15944059559947)) (node (lf 59926403964965) (lf 9298023790048298139676) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045637) (lf 860264503768612872) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415253) (lf 129757338304620) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46731190509587) (lf 107212853313564) (lf 13288505414) (lf 46731190509587)) (node (lf 35737953558569) (lf 9298113868637915480104) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 14966489108) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 882780298319200264) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237020685) (lf 981891934036115520) (lf 107759924707388) (lf 51129237020685)) (node (lf 1597507) (lf 138546787385388) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 891817740988891178) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 1044912086343712780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 8117333094534983532580) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 8043744265628499492880) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920488879339945998) (lf 981901273039798348) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957302051044) (lf 1004418178778546244) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 85771571798148) (lf 3285391) (lf 8707664936990316838954) (lf 85771571798148)) (node (lf 855780147877691534) (lf 9298113862040845713436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7986667591) (lf 909832137216704520) (lf 7986667591) (lf 7986667591)) (node (lf 16577880279) (lf 630578722407284744) (lf 16577880279) (lf 16577880279))) (node (node (lf 1745045) (lf 102265520603180) (lf 828760191998033970) (lf 1745045)) (node (lf 1515689) (lf 95663954444332) (lf 1515689) (lf 1515689)) (node (lf 139103053717661) (lf 1004423673115541524) (lf 139103053717661) (lf 139103053717661)) (node (lf 974959) (lf 8707908112678497615880) (lf 974959) (lf 974959))) (node (node (lf 990878240020267148) (lf 963886881576763476) (lf 8707755023276515573828) (lf 990878240020267148)) (node (lf 15369674949) (lf 8855392014166615818286) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 14966882372) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8707809035685718540300) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293829) (lf 3490127) (lf 8117369123332002562084) (lf 22541129293829)) (node (lf 10920940896786378440740) (lf 9297915703657241051164) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 63228026216531) (lf 954876377143345230) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911023) (lf 1044943978019749958) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 115460666966066) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 92365419544616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956272724) (lf 12818939916) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121032761) (lf 91268592222216) (lf 8121032761) (lf 8121032761))) (node (node (lf 10134659209) (lf 864786796906020910) (lf 8117513246216660074546) (lf 10134659209)) (node (lf 1126004372998013082) (lf 105558217064492) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 882810541331480612) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 8560027917512914272268) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 138549404860512) (lf 1044943972986585158) (lf 1564827)) (node (lf 1630405) (lf 1116992771199860790) (lf 1630405) (lf 1630405)) (node (lf 13282196222757368004648) (lf 15839518828) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309861) (lf 7453250299084138692628) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 8560090972305744085012) (lf 1597573)) (node (lf 303139) (lf 783705503087034384) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 981890277923455040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 105015708975160) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033517067) (lf 3244381) (lf 8707908128071660404772) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 7084387479601361141788) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5704933397) (lf 9298140915524447191126) (lf 5704933397) (lf 5704933397)) (node (lf 7986913395) (lf 1062964968028889170) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570453523) (lf 963877532305375248) (lf 108864805060676) (lf 5570453523)) (node (lf 101717107957911) (lf 963862685006004264) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 1062926485121916940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 801715504489578504) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 8117513249515194957880) (lf 14698127515)) (node (lf 1564855) (lf 1080980466318344236) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 1004413778718703654) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 8560090967907697573900) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 8707773011286746021908) (lf 4630618117)) (node (lf 1026913085091496068) (lf 7822284257551779889168) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 1080969471202164800) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 108864469516348) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143965709) (lf 3342691) (lf 8560118003799113007142) (lf 42333143965709)) (node (lf 33538124849165) (lf 981870486714155036) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510330785989) (lf 1004393985495842824) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250681428) (lf 6272523563778688778248) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1243039678052057092) (lf 1116999920441557020) (lf 129755928952906) (lf 1243039678052057092)) (node (lf 1405189058732695606) (lf 981877084186689576) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725987057741) (lf 1004400583371014164) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224653533) (lf 7748515291257270468616) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 945866977925742652) (lf 85837127537679366701088780)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1062972119015325738) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 8117450174931155845132) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 11006345252) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1134986279256850448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197967) (lf 1135023662652096588) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 1044942872669577284) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3482023) (lf 945849385739583530) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1116978477548699676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 990866691188293640) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 666607515668217864) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 116561319460908) (lf 1044932977064640562) (lf 3691175955)) (node (lf 16711688377) (lf 864791188308672556) (lf 16711688377) (lf 16711688377)) (node (lf 138553297944732) (lf 1062930883168428052) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 81373255860236) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 1117009268907638868) (lf 8117513256112264724548) (lf 778273)) (node (lf 1630279) (lf 864791189114060854) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 13556768842) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 1044912087149379596) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188972292932182022) (lf 3277139) (lf 7231952429390097743908) (lf 1188972292932182022)) (node (lf 128104447402149) (lf 85767007600668) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438002440724053245970) (lf 981897974907617358) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 1062972120894373958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035172900632860393480) (lf 3416479) (lf 11946328114) (lf 10035172900632860393480)) (node (lf 12416491669) (lf 7822203205952626606120) (lf 12416491669) (lf 12416491669)) (node (lf 1794139) (lf 1004400582834143244) (lf 1794139) (lf 1794139)) (node (lf 140754200477928) (lf 93467615510536) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12416360585) (lf 927837191689322542) (lf 8560280139982768406578) (lf 12416360585)) (node (lf 68723839311931) (lf 105559559241772) (lf 68723839311931) (lf 68723839311931)) (node (lf 942115) (lf 891802892548751396) (lf 942115) (lf 942115)) (node (lf 8658067569) (lf 8560036924712169029644) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 6198808649475800924176) (lf 945866980207509578) (lf 1826967)) (node (lf 1630345) (lf 864793389479493690) (lf 1630345) (lf 1630345)) (node (lf 16175145191) (lf 97860763222066) (lf 16175145191) (lf 16175145191)) (node (lf 3309863) (lf 97866467393556) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p31819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c93952a780720f42952c3c300da03d41fa52a3863a1eca950c5bb253f014406b529d814e109a94dc3930f1649d4940929990724a5e4828812837f15942b981bf252b22a43eec8ff0fb94a4e10d929182d6062a947c78b0aca198c22c8689251b4984438528b8e2e1c542cf423f8a562e3206bc227047d034e069801901ad4a26114825aa50f029c21447b384521eca1dac39b07694a160c98508a507199434452818cca090c169527f814e10aa93ec71d0912147293dc5b70c4a195a93cc565042249cc2b99277908222be45888aea4eb0e5c19b927384220eb2938c3970486199416981e3063549be0278031005d49b60b4821b0696062a935c66d0ef107662b6839d0e4a1de20ebc1d703d20762919c58124661932934c4bd0232050211bc5a9046d018e2e8806307d1499e10c818aa4cb01ec92dc7f10f6f23e43db5259843e0b0411c5257843e1fbc11b525188e2131a384c71b0ef11c16384875f0e09493e3c98740a48b087c11b523d919e1fca91cc273046948de39684410c9948d692e8846a467233447b88b4a4631cb425d86c2a10f087c01e9086a45b18543255099843e0acc11c50978426061a84ac0cd038a0724102509187a21934844c84b119f23c446750578e5e1b0a401d05710051e9e3d388eb0d85421e1618238a0b31b7c0ba832e90bf217c82bc8f7108d41560be817704093de62d88043097a0f5242ac59b0b0e0f72429c4a902360502402c5b304711ffe36f817509c91fee3fa87d591ae1f523d2c6270b3e00ac15747a18ce60b723a5c7190a39049605280cc80ef0f1403b41238bb60a0c191806f04b901de31880b10851001e0038005100900c609281230409002607c80e100ee037c3a580090f4a00dc3d0803500621fec7f183c107ba054406b47fb806e16f483647a5801248d43d0c0350f4a1fec01885c107820f7411380d7047e056c1fb90070b9249343ff88531fd61e8413d88c320021bdc2fb85a520251fee01885c107820f7406b815b24c91eae40c88f711c91e9601c8035006240140a780d6801300e401b8033001248c47b883f71ef23dcc2d29054801348e491b8033006a0fdc7c6924d10aa1e9443e8f5f006217041e083dd092e130c00480051f323e4435192448e97037c03b80e101f200dc01a922d0f563f8c3d5874b246a00dc3fd50558b92493492d885290c30e8416d47fb8062035c06881cd014a029c1fb886102a21fea42dc5710cf211923fdc7fb10b648f23fdc6350e9242643fd905490c3168c42f88610f421e9446188e510aa49348489095095a1cb4377924690b718d43a4885b20b2415421a9068a0ab421c84b8733095a2e8a42dc7fb086a422415d90568ff7415415d90868e971fec3d592328e931d243ae874a8ff748d43d5c035249e1eac42d80310b82089c11f85a301a2029405390091fde18541fb87fb200e3fac2e4924d04f6214c80087a10dee230c2fb523d8012000c91e47ab807200d43d59004900b1a9417447fd82d20d1c0c147fb8b46002400185cb24b21fec3fe87a10f4a230c40288610bea4944321841a8f57168c3d5524f806a493c92b9265249e216c92bc0392255493e01a924f24ae4996201900ea4af493c42dc03124ad1ffe00480070002174412383e70ffe229442d524f807200d480285ab0f5700e401880d701a2073405280a721ca44848889125219210d43d5522d80ee038401b8033249e3de49169230a49f0384927522fa45e200a931c75b0d12240c930c90511b1497e47b885ea49f00cc9278f98a4af17041e0815707b9493e03b803124720f042e083dd246e495c24b85ab0066002400084c50dde3e4c1fb872d1f1a493c2e483e724bb1e84429525b8f42230c91d5259800e00042e58246a487001c0029242a4af00cc01a8f5ea4ab214c47b88c290db237c4365059a0b2494440287a510aa49341fb9094a4a723dc401522d8b4600dc01980391ee2002400083f71ee617241f386ef10a623dc46185f70b9248b2928c0070006185c14e4865886a4492414c16b04091ebe3d788288f570024003800305760a74401880b0f421eac46688650c9a106c39791dca1cb185c30a90e4a49f230c472924690ff1e9c43f524d80120004925c5c907cd49262fb88c58f4a2312923c5f70af61aea919c40324654916269847ea4870d9435282ea903b1e9c40e52418f4a215291fc6ef1f3148f630a841aa4771bbc2fb5239807200cc7c55237807200cc7ca84031f1548d601c803720c148ce01b906aa46300e401b80331ee2100c7bb522f91ee233216bc3a105ad48b61fb8f72a44b48947b885b91eed48ae47b87faa453206c403c8f1100d489e2e585f6a44b16ec2e08fc08f93042432ec8ad0cb3237c3e4417382de05cc01741718cba161432c416d82e205b4017522382ce059401743b387360eca910c719033e147290fc0df020d1ece039825c87570e4c1d547b18cca1e2c2b380df041e15cc45388ad0f661ec444887c911ba142408284390d0d48767c082c321a1486e7b6906d057a414a90cc2c31f31466e10981690315463e90c919b087e463a90cc4390866465211ac21f0469485e3b2875d033a0dd290ac7650ec6484e035806f0409410624d84ab20813d6e9099215006600dc7ad5215a4263b6401e8eb8a42700d401d80411d75484616282bb1f01483e15d82c120a5) (ReplayFast.packedGroup 6 0x1ea2451c8a511452236452888c8f8722943e14881914a22022e9c8df0ba5237646f88dc90eb237c43a488591e62212090c8ff0241235e47f88fc912723fc449486b91fe21aa416c8ff1059203e47f880e9173241445c47ad920a1eb2448c905112121c64828870905724144154821920a2082460c8d711d5228646b88a09117235c445483591ae20d2413c8d7104d227e478889e90c723c443147c191e21f02444c8f911111fb647b87ec8f3f23dc3cf487b91ee21ea3adc9090eb522fe486875a917b241c3ad48bb92161d6a45cc9030eb5174e46085d28b0322ec2c048b79172160245ac8b70b011fb645a85808fd722fc2c047e9917a16020f3c7eb03cd1f963f481e68f9f1fb40f347ad8fca079a090c7cf024100563d680148f531ea400a47a38f4600523cfc79f00294dde02b84c507b90dae1ca836a86db0e541b645078ace141a26dc56909b511562b5845488a715ac22944598ad6116220cc3bd083110761de841c882f0ef420b4481877e1202820c4b320814d461e09350a69b15b49a6533b84fa4cea99ac39d26691d2e2b6874a87630e6c1d8531584524c5298fc3c1263d4b862b792e0a61b08ac9865307873a4c1a98dc3c726354a8e2f292a2a6eb083c96252738f1e49ca96dc61f25b54a761e2929ca55b1ac4956527f878a49fa7bcc3b91ef1421e2d79086a50f0f1494340638776018a42ac05310a949f62b6927c8f430e843d052218aaa488216cc3a105b10b7e1d082de88cb15c423242a984560aa2156c22b05590aae11582aa8a3315b428c43dd87820f72216c3c50859109e1e28426884b0f14212432d873e0cb2198c39f06610cce1cf8332891b0f1c2464379873a0de21b9c39d06e50dc61ce837084bb08a412e42598452096212fc22904bd0abe11582ae892b0f1c24a448f878e123a12bc22904ad13a62b784e889cf15bc27344e58ade1392197c39f065d0bde11682f6856308ac15843f587860fd2214c3c5085110ae1e2842a89270f1c24944e18ade1382271c56f09c50ebe1cd83ae8a4315b4290451d8ada147228dc56d0a35147e2b6851ea6930f0c9a45343869e4d0a9b9c5bf253d4c4e1e39312a5df08ac9775371842e4b2a3ffc56f0ffd41661cf9058824708a4091536f82320ba495c8140a6db239436042db84ae09742ef82daa6d71ecc12e85db08151f9e3f381e684b7160c2dd934b04b54da602183d2a6cf05049b2d2d107a520064798800a65305ac9948184904723cc4115363a6b61b029b0c6730d354d7e360935d87a64d6e42788eca6b304649985357842e0eca9aac21b07654d4e3eb88eca6a316f41ee534f8c9e19442cf534d834e1d2a9a5c06900e6102a9a4c0730bca0fd29a3c22d0e361c5417b40f181e203b401743d387720f4a9a2c01f0b12035a9a1c39f0daa05a41975341a01a445c0da8f92a67f127425a84b1205912461e38490a67b05ac995533b844e012c98a858301ad4ce6104837d0322070299bc20b116607043f1c8450fc54cd638d83729e7313c42768b389dcb19bc336859e86570e7c0b4832a9d8f3b1c77281b903763ae2772cee5036a3b4276fc5db0c213b1e76f8ec7036e3ce27e9c431087e3f4a967c5c1259d4cce3af87670e814cc61dc8043027e4b441e944918d621242997c3c707821332996cb73156a2a9c1bd8a8ca65715bc36d83f109cd4ca62b787b3262a1b6c2735327a256404c2539148892304cc24853258816116c1fa530d878a18c42cf4b73a61a2e0c1be8b7286eb0e741ba532383d207cc0c153218c2e02642c0829d117e203641b880ca63f01641ee530fa61e4c7610981f303a54c6e0948492a6334c4498a53179b0e12646c2531580d20972989c56d0ade1232988c5e30bbe1de2174c22505d14c3e1098182a61b0e041c38c00a6170b147b65309878e04a424853078e360dd2982cc25158a0df460253038c2e088c15d9232a4d71e4c93543b18f2a0ec2980c3c709214bfe2df80d6a5fb172403092fb8bee01f497cc8c90f7b22943de52f78452176c12c52f58736086c1d8526181be0e5c332878b25021a24409d26110254bce06f82d286ef0e741bb52f1873a1c6c1bb52ef8c6202c415742dd87420b72976c39b042e0eba975cf811f120aec7cb52e98b4e17da972c6770cea167a7edc4d309f10f3e1dc83ce9f87088c04c829e9f7f102c23083f490070af44014fbb9f763f0c7df84311fb53f0e7dd92e5085e3f0a973c5a707a54b9621a8fbb9fa23f3c21d8fbaa5c71d9c3ae8706a5c305ac27252df807e4b6296ec1e903e6061296dc223013e0a7a96cc5ad07a9200e21f85ad0c2e0ee41118099007e0a7c40183d4909f229442752d783d207cc0c552d582360104254880525a71fec09f47d7914a1f5a968c8510fb320dc3ec52cf80b2035a3d9c5e50f654b36332839901be0b42965c79507654b2633286410d0d4b1e3c183a8a58b15943c58572a58708741d952598b5600dc92c52c18b561cbc32652bf8b5e185c1118099210e0a7495ed2530fdd4aee35284b5023204fc17492b990321f4295bd28b0f221de237ec3c30ae215bc1fa46fb8df61bf43bc52b5896a04fa959c09f0539206647b8818a5634ac42d985af23d94ac684685ab211d06368308265215d06260c481eb03194abe0ab84cea55b04cc24a4319872e0c62955c7b710914aa62dd80d6a4e7)) (q (ReplayFast.packedGroup 6 0x5c01080d4a91706740e754898f061c3429993f6a90f06741bb548582a20612a41c2b51ad94ec682f8f89056a431a18cc163063120ee14c837b0e26065c9d8836d105b20b441d5453a8a60f42a40c627055951fe10893b0a7a31c4c9e85401841a4b343c6929710720eb295dc54b0c7e1dfc105940125764dfaa1bc2070efe02fca1b547d817e081ca3dd40128f3197408254398f16083ca1c54778292055401747e58fca0412a3ac0470199139624184e4a8c719e4a31547384165002a38c70d0e7520be41781c0a8df51bc56f854b18d951be2a1853f158951b643a88aca8d705d42735469904a22fa9bfc78126fd519e07882dca8cb0f1c1e2851aa8c703d416e43198d9a0c623e7c7cf10f151860d18204a8bf01d4083545da726041a608c70f0e1a30423efc1070fbe0702417c7e1105d4aee4568755257504960278124a8b705ac96f483786da142441b882ea8b3231445a480b8fae202aa2bc19506d54e3e07a938ea8ab1f1442847a98f52202aa29c5f728a32314424544f80a64d42a0ec39d283951361c39440a89708449d6544984260752a23c8931151511641b8508a8874ed493954418756070ca1fc7e1108150f60708104a8774fa41e954398cc6038498c54378c7e501a355c6ab0dc150d64578572a5871e6c96153fb83224feaa19c199033600baa18c16b09cd4fee1c293faa597087496547e58cb21f92a17c89310e550b60ce92f0a8570f7c22c54158cca037c45388ad252e196446e92cd282a0412a14c7c511a9509e7c98f8b085e3e3aa12c4332251508e36b8778a843103ca0fc66b08ad507638f837528371aac3bc5419842e505e3cd83b285a319ac1685415857a1a1aa09c5f7282323143f8540f807e031aa06d40d087a10dc890540da24a10cc89d540b8e460ddaa04c21303151476241851d0ece1392a03c0df0cca4c62a02c38b0f060eaaa01c0df020950062a187810ae54ffe45688dd0cb2229c94b80df0cca4a0c482826d020d4ff63b48376a7f71c3c1b653f98c4e0aaa414c56f10514fde1d593f58e764fce46b883aa7e3083406093d2a7df05340a2802ea7db05440c453eb89064b8233ac2d705ba19d415753e98ff221429f3d2970f8d4f96389840f0a114f8e0b683308e97122c3a553e181c611629efc54325294f763928520a7b7086c1ae83b4a52b082c05e9375252a22b40f0865902094f6610c8110a7af05a419753a98cc64ea29eac04f019d4f4e1d593b502094f460cb8508a79f07b40fd8184a79b05a419853cb80d24a229e4c7810a7e19149bfd37f0ae54f1e2ed9288a6174ed41d540ff8f961f8498580fea78b067c28f53c383c2198c22b53c18b5e0b0c84393bfa47a193294ac20b25294e6e109815103a1492e387924b0cca0a6446c929710564e6c16853bd83521c9428f468b8ede139a342c68b0e9e1a129ddc20b0ae54ee610493b78f1a0eaa9dac7cb10814ece0748860a7631e3c1d553af8cbe119294ad375252a070a9d6c78f075649de93b8572a75705a40c353a981c2115a9d3c659020d4e9646e8688a747011c9d0c0a701a94e7e42188e2a73b12c4881539b83c20db29ccc1930e1a11cc28353978ae64e5645788e0a72721c43e353918ce621829c7c67910c14e3633582d2a71721c422c5327a67e4c9a9c4cf0f09623c729c3c107270b1f3434447df8cb21f7a9c1c87f10994e060fd818aa6ff1cec46b88a8a6fb4dd432e8106a6f709b483547e9909e1fa2406c80d0fd5200e88690c52206200c7c35379842e0ed23e4c20f01821f242b9406780ca019c102536b8f521fa2994c5b70c214c963e49374a643079c45d5319820a1a1c3e6c7cd11c54c2e0f081c2a5e716c49af52e78b6e3b7a96fc3ed09cd4b660708106a5ab41842d8906ea5933e548a882bd219d4b1e07682d6a57f010c9af52bb91ba1a1a95ac67305b120c641888b2a4af16c492b5095809e4252959c3c526494a9e1119320a1230ee484852478b4a491a3d8c5270f610b6e11482daa50b08a49b5425b8452096a93cc229265149d61149318a4d7089495d41bf841606fa934c0352569492e3bf92c88f4b08ac3d252318b5648c291bc5b320ad42662d59236921b0e4c93c490b887e4b7a484c03925cd1c5e38b926a920f0b04985490587324bca481c393258d23fe10f92d491fb0ee496c48f985864afa47bc3b9254d23ce30f92b291e3159c94248eb8776492a402c0411009237e2d99098846f087c11b48b18f1e49d2452c04324d122663c8874485cb089417243ad87260eb2168c39905a10a6e111829a853f088c14f429d84460a7220fc3bd083d2116106921e8ae715942b943e387760f8a1f4c3bb07d10c6e1cb831a8493088412442478442091a169c39905a5106e1de841a862f0e5c18b4315872e0c52119c21f046508e610f823885d7089417542e7844a0b9a1d4c39307510e9e1c983a6874b0e4c1d243d187720f421e6c3b907990f561dc83d488ff0efc23f43e587760f921f3c3bb07cd0fae1dd83ea88f70efc23d447d877e11f2282c5670a0914262b3850888af15ac22b47cf908a1f3a421c845108520c64228830904b21144124817908a205a3e6c8450f99079e45881e68fc322c43f0486f916221ba43bc8b110ed20de45888988f9722c43e54015906e00523fcc8370ff11f1641b87c48f7f20dc3df47a9914a) (ReplayFast.packedGroup 6 0x18ee1dc952b1a4e35f47048e7b043e0114a878cd91cda098435184a5248a1fbc3fb87f5109e230448488fd0d86553c31d87ec9a4f3714a878cd904c2349c6c58e9d008a359e2528d5da8764912693ccd904c2543c2e483b9073a0e7c1d08cb71b061a8c2528d5d04be16342c782f7004e049c1588d271ace010c11186170fd20f4a6aec3b9073a0e7c1d0805d0042008c03482f7197a165448482b1108e359c111955299b30e741cf83a104ae0964011953c996f011410f85c90772491492b87f70fe2213c46283d307a253ac2fa86b50c721fb223ad52b073a0e7c1d08cd91d66371423a802300d20bdc2c782591cca3a046758d9104c200e4749924488eb37146e9839d073e0e8412f858f05ee049c12b82612a1e54ac6ae84751afa39b465b8d489abb362c74e8d5d196f011411b84a7287511d61ce839f0742097c2c782f7004e170c2c6825704c235b41dc821f008a08dc3f787f70fe23a4c92e884f118a53dca9883d307a217d46ee8639085232dc3f6844d08ea0f8a66cccd91bd9337605282b099b337046b68dd32a56011466c8ce71cf6536c14082611c6a08dc3f888c50dee53aa66cd54b1bba386c66c86171b513366aa58ddd2aaa1a743538045073e0e8465b826104ae0964a6d8cd70042163466c925d0856211c28583d10876337265bce1b008a0e7c1d08de71982336415b82350fee213c1e883d3087610fc24b8cdd1d6a32da6f3c045073e0e84034825f0b1a53dc11a87f7109e378c1e8843b087e379ca8a8cf6aaab552c02283b92a9e089445a87eb24821fe466b8261046d335ea95839f0742095c12c94db00ba00842c68cd119ae10a4aa8c44d11d5552e206954b2a61553ea95839f0742170c2e4825f00d23342aa5c76d073a1ddc1cf83a129ee1634319825f00420aa2a98c431008a08e4a97c7f7109e0f42a7bc39d07420adc1558da89b8337041398d909b8354ac6e04eb58a16029c249842b0046163412f4e93807235ca70bc0371c2d35ce0308d729cef00dc3f782369c370e741d08e0f8c6202c41584dc1873a0e847328e811b223ad40228e0f1b82385c47b843f0862348c74980a729ed385eaa588509c1f018415b8dad846a35ce3fb87bd00f9338e6ca952b073a0e7c1d095310b0616842c285870b8216e42de825904be098402e8021004601a415882f719c60f5c6b98e811d66386c6c88eb51b820eec2e48225006e185c15b82350fde49743f683e90d4e13449808ea29ae70e741cf82f707420ac473b8e091ae638546d68e170776172410f80370c2e0adc11a87ef24ba1fb41f486a31c1d39de1ce839f05ee07f43b982250d4a139c9808e772a5e553c24e8e6caa5f1bbc1ce83a105621724aa885f71ace554c4614e778d4a39dc6c48e99006e134c24e811f248a54bc23f55538b920eec92e87ed11d6187c30b844d08523a32671cceb19ce33446718cbd1982332430b83bb0b921bbc10f86a528b217daaa8c5c90bee232c3fc953eaa9f39dc6be8e091d0200dc35286ef0d82538c11b554d8c3e106aaa5c7f9046d552600d83dcaa7b163c17b5531aa621014a9e5547823254ccaa2d35324d154ce2d29532aa870fa423f954190fe2162a09c5a9282608da3d8c1970e261ec2a9fc037046d54f60fe81ef02ae0612a9dc02101a1496e92d8234aa73169437792fcaa6f54ac6ec55358faa04fa3d1d2410f4554ce3529512aa6307f40f783dd00ae01340c2552f91021fdaa96c79f0f6a01f2707c4d12602383aa95c39f074254a62f2807304bd38ce71986f70de63aca719ce330dde38daa93c60b0dfd54961cf83a12a47109421395218b1a008412f551f8042033aa8ec09b0fee1f0c063551b88b601daa8cd43b0471545e2e483e2aa2b142c93f55138dde12d43604b6b870a2daaa88c7f511821af2a87c39d073e543609986b105ed542e37986c0aa130e741d094f4aa0f0e741d093f8aa0b4d4c09f55018d4a0464a8082e9103e540e3eb813eaa030ceca7fc13f26a61b02a7ed429018d53ee04c80c6a9f30d9430b8fc2a9ef18c415854f5814a0aa2a79c5c929e301841f454ef808204fc3fd9244a9db1d943b98706a9d7172497454e98d4e047c23f54e78eca1dcc38154e584721b04a71c8c10fe9538635286c0a9bf0d6ca6ec157030d536e1cf83a129b301a412b54d78cca1a1aa6ac3950e1e22e2a69c78d27a708349e954d1a7d208d2a67c22b04520b62a0dc79b27b51abe357941a8e771c3c39d545f8bd2517c205541f81c6507aa66c16b0309532e3af876f0d35532639a943512010ebe10d83aea98f01f492d9244a98b017c01c807d29874aac1e740e78f221c0a072c0e501ce00ba9dad3b507590dae0c8870f06d553063c085290ae552fe107943ca97b1b340b1831aa977149c8a654b984de41aaa5bc5b507a552d6836827122a152ce785910b04e64172a58c16d005e0bbc19754af8cc61a1a937c0a5045649baa56c0a501a952ae0288294a9531b2c18d54a79f2a0b0c83554a59f0e0b0c82e51a5a9464694379920ca9471bbc37b91a8a943030c7cb4bb1a9422ec42958a8ea94314a42a18a86a93f05d4274549d8e1a4dfa90cd06f24324552a4dc199039d5266098812d0409525e245855ea92b190c31f8bbc95bb14fc2a0852715b9524e10e8353075d52461a992eca91f14fc2a0853915ad3eeea068fbaa91b))) (q (q (ReplayFast.packedGroup 6 0xf8e92e887b08fe11f42bd840f07c5214e351958310a5552621883cc8fab161caa447a78f4e213231dc5830c750f3e09f87d5109a0f3aacdc5bd26ed566621983d4ab2f130cab54ceb857a33aaacac56f0ada15c42138425004e165424a4e939d262142ac9c4c50ab510b62b68571016218c421655918ada15c42138425003216141ee558f88b256363a78572ab17230435d55898ade15b4ab35587887a0f52ac2c13f2b074d4c361558182b6074aabfc76b0ec61d12168c0e305a155c6ab88572aafb13d44448848aaf7073406955798f821ee2abbc78d0cc60834abad3a5075955ce3c593752ae34e5434453a5a74a20fa39cd3f30e71496e92d8080aadf04a424a556d9182231aab5c56f0ada55a6094848e9c6b1a9408c83d3108e214442688190fb238d2ab3c3c7255933ce687934919e555962b685712ac7189421255618e4a06a41bb54278b6223944768819109e001c1e953f78f061c349fb4d238c2a16b4691540da81a509aaafcf5f201210cc802555d84360d7c1da555b8f2e1c1a384c7930e1155661a68330a5730464352813f25720baaa28d4510be9555e2d386f704d617daa89c5a52a2555562ed8eb299c7026c21b8ce2aaa70b0c402554f90f61f42aa5c00d07d154fe15f8238aa7b1bbc2795537836a214aa98c7190a3154be2808c56aa4b189c32d55218c4e195aa8cc6250851542e35d94f78c7e17c2a75c6ef0be1527e2c69288a88318c4215543ba82208d2974c09b08720312969c559033e158292bc5590ac248f60cf8520a47709cca9f4ea38136185475150998b92415e03083e69f87344c0da88ed0fae214a75ac617057a3f0a759c31d04b93aa62e485f69d4710e420d4e9da5a6421a74cc8831d271f6409f4e8d887e0f42740c7670ebe1d0a73dc0af01620dda73bc6df293d39b601e80371d91399601380d49cbb142c98d4e3f808a52da71bcb73061138d646082eb114a0e143614e3384125102716c3d510a21fe411c4e17823e385a70fc5b5008a08e270dc5b5008a546270bc6a70901382621886150c99376600882ea91eb210c47a4c13982630542958aa89b6f23044684833903220ca6d7c78907592dd61c58b7499bb4d743614b7399ba2dcc6b64d958f3e1f423d4c7a911e52dce6fc8b7305fa3654a878dd31a66378c6e6811b097a010ca828d1296e737e46e98df31b2a33dca8782fd05f2371c6e69373073a1d943b9839b1a66378c02184bd0d46046c6d7828b0e0237b43788b730d824d4c0a04daf83fa07bc0c14d959bf216c46e94cdd99ba16d42d98e649b23185c3254d7d804e006c0684d5d8036009c0674d2387aa42243254cdd9ba633746998cf71bf20114a878d5d0472348c6f14d5daa1236a41598dcc9a4712a408d92d29a2712a4680c6a320ad33766e982fb023a011466e88ef0ff249141318dc699bb0bec6be869d2a1e33746898d231a021294a854cdd85f635f42ca950f1b2a364466e8d5d1b6e1bcc6d74db79b6e1bcc70f4db7808a50ec46f4d5d808a04746ae8e3699bb0e741d08cdc9b23543c6ca8045023a36446aec2631ab93656258849b1d45364617d8d7d0d3a38dc36082fb2a1e38dc2528e2c9b131bc43604d77a87608da6a4c2c3046933ae30b909899c7140420e4cd9a47a192a66bc6f70bed33262e485f4997b54bc922411d9b2a0e7c1d08ce3023a4bdc13f82851ba633240228039197933261cf83a125ee09fc6648d6c99a31a5493d4cc98b6a0e7c1d085db04be017497b8261050a49143fb87bd00fa330a660d2ab07a532c60e680ce904b0114a1d8234901b00e41e992ab00f50e460228d5c823b338c6ca839102391b963d388588d6b187c40692da87230e44a95840a8c77163432d461d873a0e7c1d082ab2a420aa2208c7bd08e90e4613e94da823b338c08e83910b52169c6bb43919cba16d46c4411d823a37b2158c8c525d104766ca8ce31ada087c2088ceb1c2e0ee402282b1248a1fbc3fb87f110321ef442788c50c76242425e84a51982332497485f50dca1bac35a87ed0cc211d419a8d952a560e4465895071a9236dc17d861d1c1238fc45f8365104a0bac173811d06353326a9585c91bb13306a958cc10b9239b4a878302998338cc974463b882235b402282b1248a1fc4462839f0742553c31d806904be160c2c68d910be918eea958cd10dde18ea158c0450772087c1ce839f07420984139825704b2536c66c954f0042163466482b10d4a330470d87ef24ba1fb430f8cd69c370e741d082b11982237c6654e1799c6374a6f3c5c9247537061858d7d0605364633e86569b1719f40b84ceb9b2a338c6b68ceb1b16232c3fc9245008a3992675c26104e6536c6754d8b9b16338c7324d8b9b2a54ac74085c90bea365467184111ada011492287f70f7a11d433e839f074233ac034825f1b07160c2c686569afb0e741cf8d67824e0bda693c33717e1339e3129286996f12f49ac463b808a349c922447580c201f2208cdd308ea18eca9b8ded196e362c022841119ce536c14082611c6a49143788d278fe22314a754411808a17243528225077201841398e771c2e49743f683d307a20f9c25b84a5089a10447548e9d1d1a142ca924cb79bda35b4352839d073e0e8465b826104e6095c12c94db2aaa00842c686170562330231dc4750c76362470a80452a1e336474c82611acd) (ReplayFast.packedGroup 6 0xcc97e447787c2091c05a8df11ac2363c23b85a708f2398a23bcdf1048e35841f08d8f2b2a3a842168dbf0f4a02d42b68571084a184c23c8e63007e11dc42383d3094a3ada23bc22308ed11e62b68571084a161421693771d5a36fc3b5876303e207e42b68eb70e820bf41bb8e4b03aa38641b2873118250f861238df10a060f843d284792b2a3a823d2c56f0ae2172c2e48da488f311e42d4821f0ada15c423b8613084911e621687a50fde568a23bc3bf0fda1a8c75b43e19a6e32d430b8099048e10b428187a5007a37c42d4821f0ada15c4aca8427084a3794010858d0b0a1bf46ed85c907c2110421f8deb26ee375a1f0c3bf0ade15b42b88b8d170e2e2c23c83e108ee4daa6e8c6a31ccd36ae2629590996b091c2168daa8f4b0b0c15a8dbe8a075594123c2471a6e140c3d2803d1be216a410f8de11bee0b0c84384390c2a026c6768e7f092e131491c47a5807a37c42d4959b1bae1e9442887f91ba20afcad147a599da32d47428e95094a0f4a281c2471a6e140c3d2803f1bad1e962628d710d67170498f4503848e34dc6768df10a0637f43598ea11b1e1a8c02a849d0f4a398c2628e748f4b1bbc2d2935e8d67091c69b8ced24a235c43b581f90ee201542df80d705fa0dd435987a51ba20ae46d547a58eea080c31382ab0f4a093c16e52e9823e0baa928c2471a6e566c6f08dd708661d8c6f88dfd0ee21bbc37f8b9291ab15b42ac855f092e06b41ea9455018d140e6fe82470a06494446a8de09ceb17041ee48d58c2a10e473a87c511aa4b046e84e758872026c2b680c7035a156a3efc56d10a2212c3e28e748a071f7c2819251858a37423efc6151bc11f6eacf88488a0737841238d37098a125c6f885a319da148c04d84391bae32d469187df108e2144425867f00ea497c3e288cf1bca3a8c20e92e9018e4b0428180e101fa102c0e083df27161f6a3efc4390136168c65a884710a2212c92f87c5119e3794751841d25d2031c960850301c2081c3ef5239877a1fbc3fb884f2b32395c73384150d461fb273fc56d0fee1fcc3e18e75919e031c32681ad0e4e1572735c5a9247138e62d482349b4b39fc9a48da49b3f2b5405e8a549acb169c2d28e669a9b3a943788e2e9a57189c1574ced898255aa671c5cb0b9235949a48d80996b10cc1e84c61a8aa0f4240bc2250fda1a946b14247816a07c40fc82471aae35440e8881697eb15bc2b885cb0b9234ac9a48d4c902f10dc6b18df10ec61dc437f86ef18c2106e562852b18d9091e20d8247102e2fd421b95970ec61dc42b686ff196a338c28084991921338e75284ad18b932d66308c6d02a214ac5624c618ada31a25fac41b048e205c21b95971be21bbc2b68ea50a02319c2b7856d09de3182565c6ef0dee38e240bcdf11d2a2b2c377881695971d8c3b886fe902f565c742856f0ada0fdc73584d3193a32842938c648f9f1cb462f46e98ade15c42e585c91b3e4d2473546198f9e115a20ac56f0ae2172c2e48d9b26923942123c41b1be21d8c3b886ff048e395473384ad0dde18643748d9b082a366c0ff856f0ee215b464889ef098e4ab4703833302fe2fd41878e24882b172c11086ef095a16941de85011cae55ac6d184150d3a1bd2374ce670dde12b42d283bd0ade15b42b893491ca2172437485011cae0f1c956956b1b46381c20a869d044a1bd63f6936c8dd307fc2b787710ada32444f784c7255a368c2c7817f012a0cbc98a46199be215bc2b88ccf006618646cd861ba692102a30cce670dde16942e592fa848f1dc43b186ff083637c412386ef1b4e2b2a123cdf1048e172c2e48ce0848f37c401f85a70956561c423925f1d2a338c42488c510a21efc1dc87710ec61bfc56586f50dd21bdc71c8e751b46163c12383df02fe102a123ccb5245637c42b18ce11d0608843f6861f0c32186c45f88170dfa0ffc02e8ced04da17d403d92cd048d39d62b7856d098e3a942808c8f09de321a6d3c03f0b4e15b42bd85cb0b9233846d384b7098e561c6488c93109a14a4ac54da7807e55ac24b93632b0d33862b785711b4e4d247414acb887a00fc2d383b90ade15b46708e950956561c423925f19c639d41e392ad2ad6387411287ed18d210562b88415190214ac0a88aca9ceb15b42638ea50a0232426d1c56f0ada55ba671c56f0ada15f434e8ce32ade3a92670c03f0b4e15b425b9587109a230467084c71922324c29486c499c312dc2d3856f0ada04a424a869d0d81106e6f8856f0ada3a2475785a50836125caa18ce11cb6368c74b83c7255a384c35286ef26bd368e744841b1be23abcaa1925119c337c475785a50ec61dc4acb8e970dfe1bbcace856f0ae256a42698e7526920fec6d18ce125f7017c13692faab5315bc2b68571193a31f42078c64aa87125cace8001000a00fc0198e5b19c2565c1fd8e971cea1a8c26995428837106c01f80331cb61014670441b9d5e55ac74b86a31be21694744809b2b52569c9a88e5b094a10cc2b7856d0ae2315462b8c4907aa11e420a841b108d4d4602b9350ab5355ac74b8ead08723abc6f887630ee21bfc24e86ef18b9569e10f82251b0e0bf4709559d8ade15c42e585c91b464d2473a441ba4be0ef420d879f0fda01741f0959cab4b044423755a38b5200f411c55a184e208daacfc8c50be156762e186fd1ce911f62b685712539)) (q (ReplayFast.packedGroup 6 0x321e3319572990b0d6c0c34c11896a12cc7334bf5841e53023eac7d5091d2e3635282e8965f134c24c8c86959721ec23f48d589a653a245fc34b030d205e59784ef16611f8e2b785711bb64d246cb46e989521b0220ad4e324890fee2e485cb0bd2205c67083fb082a23544fd81d50fc50fee2e485cb19c21bbc3b885e90ec61bfc40b86e907f6075469b87e306ae055c0bf8b3504e622fa1fdc5c90b961ba42e1813503fe07c40c28357068e0fec98a8d9c93f71bbc2ba857b1719235637785750af64afa45bc84b119e191a40bc5c90b9633842e485cb093a12b425a89fb2b3a33b469b46e98b92172c5fa89fb0dd2127467046e98b9617245fa89fb116e17a456581d50fc609c469b8203102e15d42bd856d180a105423e86e919c2235447288ef10f61fe4922800509021404ace81cd2b2530160228d7697eb17a456581d50fc634dc2e585c9116e1bdc2ba857b2b2e55ac6708415092e2e36022935e959707fc0f88135030d27ee2b785711b424d2473848d58aea15ec6c448bf8ade15c466a9349197d22de2b785711c524d246cc48178ade15c467947e98b2a161c32d47e38ade15c467147df814a0ab23d2c273198d1d1e92e954a8deb1efc42e44a1894210bca97447780be531a158c4d319390756281847703aa0ac46b085f386ae4dca158c6350a0615c423b856d1ac64a746a88df10ec61dc437f86ef0be507566f8850308ee07543b187710e02358c6a086f10ada15c494e8d51056217ce6b08d630ed61d8c2b685711a861d0c3978c851952103c63942b19ac6350437885a517ea01442b6937304c21bd418295891aa61a8c158855902e2125c33e86c12ada17ca158c5a517ea1c9c2ab86bd289e239c1588d468deb1dac3b181f103f203540528d43076a0ddc996450388ee01440ea8df10ec607c40fc87710ada33b40e685032aca566c17e82ff0ab6157c06a8d650e024c1c1da84970e4e00840528acb265a39347228db11c861a8c36283bf0446187c47287ed0b86172437e8e408a07075423b81cd0ed61d8c2b687430abd11de1018cfa87c31bbc35d4247841e4c920eac76b0ec607543a381d5048e0f8475b8eaf0e6639321f0c3e10e5a1cc472543e19d5a1cbc72342479a6e1d8c6f887710ada0bfc3808deb1bfa37243788cad1952149c63941d5840634dc3b5876307c211dc3a281d51be21d8c3b895651c863a5439882ff0e0238ac3788c7283ab0f846f8876b0ec607c40fc877105fa0bfc1ba83b50e02091c68381d51a4a340c3789304848f1d8c3b882ff0e021dac3a2847707c216fc6f882470cb616546d18dfd0ada12dc28186f11a9a3884280873118d5140e2b68c690836056c62e447787c237c43b5876303f21dc472382fd05fe1d1475783750e0238c43788c0517260e0c63943e18b7e37c43b5876307c20ef423b8d1b2b3a569c9b982fd05fe09843a28eaf1c2638c40b8865b0b4a1a94378867d0c2651642f944778ed61d8c3a283e1085e37c43b8856d05fe1c041238d0b1a0e349468195970e621bc468b85011951091e2df81710cb6189c123944f08da10b60ad80d287c355946f8876b0ec61dc42b68e891c860bfc3a28e950e0238ac39886f1195a149c654424783f21dac1bb8df10ec61dc46da8e5b1c7a0bf417f8e670e021d147038e250e620d943788c168407091cab2820308ee091c6f8876b0ec61dc46b186ff0dde0f846ab874108821cb463943e19ac61bbc2168d310c2e088c5fa85a3078a0f8424b8503097e354c1df86a30de9140e24b856f0ada351c26683b912164ab442388171a7d0f862168d310b4656446a3803f0fbe12c41e9420388ee0f84123842d1be2080c6b485031b0e1e946bd95971b0a4c5c6c985a30dde1a8c6758db718251e963d28d928a0710b46b48617057a02642d18dab1af600fc21f88d4840737c423b85a3048e10b42b6857104061fa467688b70a0636d420a8e5704460af430b83bf116a4a9c92082cb084e1094010858d0dfa394426983e900c601846cd8ccf04fa4a22281cdf1048e11dc10187e9116e33b421685030fc6126c6dd47e3885a1f8c6e146378c6e17c23f1c5a3007e10fc1e8884d118210b437786bb0e5e36c2281cdf108ee168c01f843f048e080c3f483d11096233c42887c5108e494c1dc88b70a461d8c2b187710ada088c04c82bd0c2e140c75a80c5212253ec32587ed0dfe0e541b18c1103220e14103867f0d02171c0e087e3117d22de676857d13f622dc2d1803f087e10b46dd8099057a2356848872711a927ee6768dd11cad1f7e30b82bd013210fc01f87de8fd3080c6f8842d171a1fa46da803f1b7a11042d184ab07a2213446089fb1b86304e39686ba93f71a746d18dbb116f1a8c6fe47e9840637c445b869d1b461fa46fe48b7971a080c6f885a30ed61d8c3b887410dfe27ec45b8da72b3922de1dc8617044622dc3f68eaf108e12c448549fb8c2e0af411185a3082a396c73384410e5a27ec91948b7887e00fc1dc8617057a088c45b87ed24661f0442394fb0a92242a3f4c6170446168c60983b90f4a567474b84a50d461fa44854c138c2e0af411185a31cae105472d83bf08821cb43519232971b37c43778dfc8f4b0ee425b8ceb2112242a281c6170446168c1dc83d1108e212c3f688cf0bd6192a101c0b50ec61dd434d820303e215c420295a488f3) (q (ReplayFast.packedGroup 6 0x18845b8867301225014af9c5b70cad57c611e8656abdf1e341d6465d8b6a19729cbcf950de23e6218bc6cb062d1a1e3c593970d0d57b63c6868696e31a3c5b85405a80a195a9cad3950d092dc6310867b0cad2a965b88aa506f62a225b8c38706fa2dc2ad1d3352b464c1aaf5c3c30782102a60acc1506fe0e2c5524c15982a0df457053fb826613327d2cfa505ed20c6a39883127f55706272855e982f068cae04aa7982e0dfc1c58aa6982f2b8c1be8c16abd31acc205555989121582a68d4d12ab1579e29f8572abcb025414955e383e607ec0599222abc315443a055df826a0622aeec15b03ad573e3c495ceabb7152c525546da8da15ca080c1010ae55766911818aabaf0fb46b455d58266124aae9c7811ac1574609484c6a5d31a9497455cf8efa310a7d2c7770eea04ac7d255cd95662ffc1c28c42ab9714ac60f55c98bba0fd2ae3c4332065571631f8e4aab83570429055c38f0e1e2461f55c18a3e122c2b052c783d64b1a7dfcfbf0bba102aadfc54b0a6e319aadec629085156ee3bb87752b73028c0508204ab6f150458e55a7a446569c01755b589de2902ad9c1c501a956c6a9b84ccab5f14fc5e3433382ba0ccaad6c541037d56ae3b0876f2a4d56a604a959cab4f051c0c155a58452089c14654f9868e53e2419c833071d39fe1b98e7f06e9568e0d282acab3f15045c8448f8aae123aacec3572a9556660a78188ab2f188432a5593845208b4196558b8c561f7aac3d56f199d36ee2b48dbb0e1a22f644988bc8bab1754308482f86d60e140c8882eaadf188432b556d89de2e9aab5c2f506e95576545838b17755566aa1859ea08b411424d9032aaaf007c01580d4aaa70674983496f86c225baaa5c15703115526a368452aa870f1c1e184e0aa6f08b41e386b10b3d25be3b0876f0c1e1c1a4b6c96d12de167a4b5c96912d6167aa97c34727ad0bc6178832eaa3f0d6c38154fb82d20d3c93354f985e24f5a380c3490e01536e38981970a0d534624292e0a98f1214270540586ae5012a60c0950529280e1058a02a97314e429d8b94a93b02a4156542fa60214826e4cdc9285e3742a44c38b15114f162aa93c482eb05d41995337a66e15ca37ac06129e61bd403d5469872e1b34a3494bca90b07cc19952778f1e49da9f9c8230635240e48193f328e1496e2e494128cf716142c1867aa31f2e8c29f8b889f5300dc92d4fa5825e08127d1d18f1f523e8c2188fa4a8d71ca445c54618962516621888fca8ab06a40d08492a8a700dc6d5806124c951460ba8330a89b142c212465d808a5132080c65d0201480610980d29fbb48047ee843323d15136a688d96a88b32a4546542189e22ee293bd27707514a963b487610e85325e05f8aec986b4d2495282d697df325c61a833917dd501611e8294a7cb01bc12e53df814e034261ec4ef18794eb60399288a6bf01bc9af53998c82190c594530581da4c129c5c7610ede1c1a9b6c3ff09cd19ee234867aa6d7005ca8f5363a69609729afc32304b94c9621c8456a63f00d4779531783f6488c982c0a505ad470622e807723814bee2ab80d281d703ac963c1fb0221087610e83b4a57f526424a52ad8ec21dbc37f520384960cc26d3c24b1b4d03ae2c285830eee480c08880eb01d219ea953d2ab11ed4a060ce8374a4eb2bf431f8aeca4a32e045c2863f16ed492e07482d68d0722b446e8682a47302940685221972a2db41bf8b769b2b36540a0520383d207d40884fe1a3da480c2198fe0a38319ec9638428a1230ddca4381a501a93f0e0868eb7808e0342757caf9164a19145a64ead8d4a4bca74ec81905d53a5e5a6838916293a56352811905d52c66a2883d094cb2c641c68a649d1300440634b8d82322e32742cafd14c20e2c5754e7f815a0ab20edc78303b5214e25488529ceb169ca294e71807a3a7235ac3bd0d6939b62d690909b1316946c44c138b56304a602c5a7180939ae01f8e8c9cb716ac7e14d238862348a725c5292939391ea5391509c8b0e0c925425b8b82096a721d4db24e939062588d869c7b16b4aa44d4d8baa3532679c20f19e533862da8ce09a9300f46a44e3180824912716c5a726d11c261ce87089c4b087caa94e218b96555a709c03b2a6d38262d68e089c0f0aeca7c4dd181c650826e4c19727c9370e10694029b7f0e349ef4dbd841e4eb26ddc531273136de1cc92809b2f16d46cb429d857a0a726dac79b076936c61c393b89b5700dc7354da782d255626d2c0451cd90dae1c2836a9b430824a02490b8772242a484c3b9121123ce11188f2900b087c4024d9d86761b2c9384d3f809634fa281c1350a05366e3ca93549b3315b49104d97808a0f426c7c5a711ed0a7604c86170539361e2d883d29af7142c2154d778cea0aa26b4c6df28d5359605280a110c135862b9946d08b1355e013801b021e072c0674d53842652126a8c1f303d607426a6c6210b6e167a036c06d0409350e13a94b89a83038422a4d3f85164aa2698c11d04ca330a075c57101d6081268dcd1b087610c48e04d1ba36210d48d64d078c6202c42aa842a99e7037ca3c937499d7082c3c7944c921b1e3c4864ce381c2198c22c4513815e144c2154ce1808a38b266ac0a5055d333e3b087690e8132fe3c886fe996b15b4a304ca98f325572480c52726e9076e299870d28e2522448081db2889) (ReplayFast.packedGroup 6 0x21ec44356a19116216220bc56b0ace185420b55178ad615a4a8b569f911613d220cc09b08315a7692f889cad3704a4017419580c20f9204ed253013a0a7c0ca879ead331a9c17456978dee17eab4ac79525e91b5e36b94308107020c93356938c2a1072b47c7ef2d1d5a4642e925d0ff25a3e4618dab0c863322b46c543071636f2324c72f0b561922b32c0e32cc949de1089276ad170e7c36a8778a88302c4a205689803a00a40685213a426097a95ed2bd0471539636d84e6a09316cca725033a09240cc217903ead0f453489d84391f255a1635686a90ef113a636b87790d5a13a2b41c0ed10c15a062ed825cacff081c1c680bd03854e36071938c8d9f1b44367859eacfb1e641aa9378a76b08349da567b841a03843c68663270d59e61a793ccacef1b4c37f56758c16556a9dad3b5020d369e36a8da6ace31804b38567388421192b38c607251536de3c88740902717bc3c280df2506204c6db40818da6139a03fc081000201fab27d14f095644aab26d64d2c9e09c4135904aacdf17843bc566da5ba07420a2c14d028a0e84078820503364fbab35c22905bd59a61a6919aaccf08341d556658cd6507c0a182d2acc74ed4082566182d2060ab2fc7fb02714c2e9858108acbb58dc892914f097a4032b26d10b2c9a4172b2dd1252286129c80656598c5a1092b2bc5570e9159563b4875d0d35594e2ff86052515050e43b8814827b050c002813caae31e2c1059570ab9b06dc0dd9002982b3054ae65651897a386a15acf95056a433ab01d1271f2a10cc89e4e6b8b5a39aa689c5ab1a25396e01d8e5a9077084441d55398d1e54e284fc5b5213d573e31a9602ab871e1cae755038f0a570a9edc79527b50bc636c82f0a98f1b5ca6353e18cd64f82720c0391c8135262d78d48a9f31b64a7c53c58e324f12a28c6df28a14eb62f293ac8c3315ac30c4fbf8236540a5f4d5eb1f7d2c0e5818be92ca230925f4c337067a2fa2b28c33b17bd593e85b826320d5593613390aa98d34434881843f1f0d106e20d8c68ac971bcc37b9152ac5b12d4738521d80964bfa90dd21b2c5a487415a8f96ac93099c85c410f821e12c42599012ac8f2d8c1218b54ac8b09e4400883cac8718a421255f596ee57d453f56418dde4d72b1fc17b040902460498090980b099c6024c8f80d2585a44fc89f1095145629a8541191d06ae0578515035558f654d8243152532f62da8045197958ee60d838715754d762d88043097a4d7436256399f2a099c7bd4bf797ee4462b1bd637202612dc8025637897612e48954bf7a0be099c856409188da0242582c33916092f965f28337067a2fdab1ac0e90221177e2ef8258ac6712fc359539fa73e57ba341c78b0d0615cab18cf0b221609b48554ebd9da609ac75e562f95d62bec19c8ae696072c9c5878339160558b690d82b7243958a6b14915081230244952562ba24e10c489e56299e3609cc836562795d6243457b5625961e24345914bffa58e499a552caa517fd588e10c9621a58e0612756cb1314e20e1c57b4be598820cec5f24b0796262c1c19c8b4681d71bbc7564091aade024410c80eaa73f4e7caf6554d813e5532b0fcb7b15060df45b7561da69a5462b0dcf6d1fc606dc83455398b7a55ba9f4c5b1214142fe19e833b16bd42061378ef6812311b404850518236129c998504d9c3e4fa46cb4f3380723ab277ec30b063a0c22048c7690ec202443a14ef98b66455277ac0352a713bc62d985a924193bae8268ef91dea3bac1358ef09df33be413882631df93be677c8f32a09b413413a826904de4142826d0bf209a09b484050bf84e6099485f509f8b5a169c84f56198b5216bc2da91e8ac2f177c9445317a2aa12f48084091812255ba77cc2671df14b562e582672825491601c92f29dd34b542d985b522553b8e35186a51e4d3b869228ee11dc612947745245a48a12f42538f50a48b3d142548f3e9ccb0994922409181224a9233dc6a50d8505b60069330821f44ac25a90048123162c2c480910eee1da43ba876126e619ec074810f1cca032c3a2816d038e0b5498b8204a6f74dec78c96171dd94deeb0c937b209558661398265216d39962de85b70b1252347328fbeab773c641388eec9ccb16f42db840b291a02442de867b021e1624732961909be56ec06a804f0309586607487770eea1ffc266928524de492a732c76f0cf6399408780e90b0e1ddc3b487750ec24b8426f8493040a143c3a24e6580363992b0bc27304ce3bdab0ac6a30d85584e78d8eed056e3bfab08c1a9260d583e8679119056641aa0b6c7690ec21d142c585890b0e1ddc3ba942d019603240e681c706120814095816d05ed57e61be95f8ac1b1e2cab8524580be4912932c7610ede1c0a922c03724ca4912904c49b09623d428f6d20923da12748f05209893612c4904560b808612f4979560980c2017c85853bf85864efaaeac6b12ba9581e0208ee0ac0b16bc92256038b5a4ac25ffcbff1565580619c890ca773483c9dc55ffa0d6433c15b9150a5d7432415b9060a41f483c86882b320d902463b080910ed21d0a908d2eb2422431c15e911aa4230ae490890d0a773431c88d82b720bd4e963c693a527712ffe5ff838116fd57f619c8fa2abf714ac62b55f9832238caafbc6432bd957d61be838716d950161c08bf896e3007401480d48123))))) (q (q (q (ReplayFast.packedGroup 6 0x11042018405013a45c480c91731e4a4ddc2e0917520e61bbc1619410813b1014201857f0902131480f8edd0b46027480d8013204102762bf80610066168c2408441203a34f469c83bb08e212fc28586b328823f947f8821f058609cc04c861728a65a3cb48879f01fa03ec04e94f302c204843f344c5880a100c2bf83df0872110402b84c523023ca48bf85ab002645dc26181290d660f742c396be898b100c2bf9377098a16842c285870b82397431b8fa920f241dc8c2803d00c2134c24e86a30d761fbca9f915e8d77497443d83e508f6113427f84248c6f10142bf885d002641ec79782732d225b42009c4d30b920eec377849d0d46542c009800d07d2216492e92411182230c45a86370d75217683a8f2705865044377917c8aff120421c84410afe168c20283f71e46405c8b5916726ee13142c385c122de41c437782c304e636ac3fa87f1118223142fd863f248e127472e916889032174240857f88060fdc8b644818882120442e857f092e00ec2d183f71ce245ba2bfc57f097e5c1a42ec481092e217425f8eef29ee43dc08d950b8d4617242d584d30dde11fc43e887b118a2394a8554f79f5200542019077880a3caa7d4c40322f13bbe240885d097e125c8be8015080a3cba42ec441230211047778075088204d431a80b5080645fc377874922ba075c0da872f2a3e2b8a2bfc3f722d1005608d83bf007601842698fa90afe15ec1f4885d0fb21efc00a813b016e01e27d4c11b00760184269847f2e16220a777c4051e513a6674c96cc9ce31bbca7f44818872110435984810036044c01383dd0b0a39c4777962d22ea35ec8c04eefa0ee35ec8394e718902006c3598eef07ba16e41fb8113007639c424f94f69ce33ea4738907889035c3c2408eef0d66100c1fb8fa922f241e408d8e709f5300ec7d4907120ea018426994f302362174b85c7d90f7e04ec05f807889035c2c2408eef0d6610e4980970909a25c32b85c4811dde1104b88917726021344b855711ae16134cb83c3f722d55afe2d1930109a25afcb84970720ed5afe2d196bf20e55c3e2408eef0d6600ec21c8441093e53dc98084d12e165c24b86d0730b5e100c1fb91732d7f5afc8b3570b8d6641dc2d7840307ee45fcb83d16b2d7f09ccb4894f2a9ef1acc83a82c308060fdc8bc91691b5609cc6b944819dde1acc21c84410b2a161c1ee8019090212d424f83f722ea100c21594f722fe142c8bc54f78b2a10a4215844d29ee142c8c054f78b4641d48b482732d224262240c58707ba00642ca869d1dde10e422094f708060fdc8bf917322da35ec214842b00c245e422684ff0236134cb5f8480a9ef3bbc2c383dd0032165434e86b3087211047d4907720e610ac1fb84ff20e253dc6bd9074a9ef046c24095412da13ea62d1803b058636ac13987f71f521f5c3de80bf00fa003409d4eef8d665c1c202840307ee3cac79185c91dde16bc79790870dde1fd43f888c1118a53dc3625707880a5c1ab84c50b09255c1e25a8f2eacf31b54b3c57058a7a2432985c20d070e02f4985570386ba0ebab80c207017e501a917c2bb0c9a48bc96d41c383220e140e1545384e6514ab7fc09b037610dc06354238ade508ab7ec60d26c15a6e35782f6a9ff1a8c08d94feaa7f16cca9f41dd80925a6a081c10303ba0422b7dc4af095a404ab7cc1ef03fa0612719c783032614dc71954d381c2534ab7bc527081e511aa2ec0e128ba338aa23c573288e1422432c43110c94bd63cd92f4aad71c7cab556f581d2492c43082050cee4f929cad39526e9436615e90d8ade74a346e854358f1650d2b78c33d24e55bbe12180df0cca24149f38106a157098c1328f0aa103420485549ab935e26ac01756ed8bde09e2b4cc11f2d310cc63b78c8f06615256312842a980f16642c5865a96db301c5ca837f16d9301e1c4837b180d48362d685a70b6248329f4c5a727d1076e20781da995f52545dc8645195d5bae2c685850c215ba62c885890c215b9e2c9858b0c215b962cb85890ca559ae115966aadc735a49d69450865f1b5419756e1a866073ab6fc09503115b76772869aadb700ec0da80c699b316bc66c8d48a08b4114259849f23c15b661a393ccadaf090c85555cd8c2e1932915d5cd1ebe06e47c442e99576317c2a18c588493172c187826b0bee230c91588190492003417456d580aa4aa2b69c571021a11bab68c4d329e55b3e0528fc2882b16cc20a9614ad9b1a8c24054118b5209cc6d594111d51068e0d381a2ad4f011cb5347998da61e6438356cb82d65b261098184ad8b06a439084912d895b1e0d496c58e4a0dd247ac6d325bd1be647a86f8ad8712d46ad56c180ae0f720d1c1a3005d547e1ad8188a7eb1e44a8f43a9a7ea0ea2a1fd43f07514f7638c85208e4306a49ee471d8e3a1c842cf56bfaa820f929c1c5b127055af6057842aad77014c05380cead7312b472c56a1aa2e5a84a9e56b78c46189428c56a3ad465aa2b5ac7f9111d5ace25a8cba883300fc20c885f07a15ac6360888911cd187e2b58567013e187c20f4e059c0a0bec711569d882e5a74b5256af8ff248eab3bc7972ced54f62b485652a79496692c8e3a883315ac2b38418ad5b12f409e42e78d4a0b9ab55c4c11cb95a962b385652d494e0e25283d327065aa62b385690d4611eab53c0a7005d5a96396854cad47) (ReplayFast.packedGroup 6 0x24cc1e083c3078a0f1c0e69011226a44fc8a38667208a3f6c269811b07c6221a73bc67d1372070c4998727239626dc29496e5229926f61ca89790cca24644dac20f0d0d26564d983c1078e47b2487c3c5078e1c3ca85466789de4d944da41c38e4e199cb7284670385199e33381c3121e11ac4dd41c39372082c3c089af0a960e544bc83c5078e26c42b988a7115221c43ee88d71ba2507c4db87211342070c21c962c8ccf26e41058781135e152c0d6872700560f0400f83c5078e24640678fbb0ae6157c45487210fba199c4d0490f935e0e544bc943708d224621cac3952926243c49994dd13620e544dc820b12b626bc2a0846d1376198c3218686921f0e5423683952926256ca6e89b10b12165c4dd890f135e195c32183c5278a26dc4d7840f227d243ea6e8395292626c44dd895b005a00942c4802b0b2e007c1e283c713821954320911b227e0e0c4d087212b8226da436c3c1078a3eec4d74395a13e0e52434c78501c2198c2f79386864b0c9412e48318c1e57aa39ac4ef12450ece3ae83b28d6f0abc430444f878a0f1ca9844438b12165c32d43cb817a3e221dbc3b70a92150c4ed43b7927214ec49e4395872a19ccb0c439593722464a6e89b1135e0f041e183c5078e083c418852310da26dc39089a1076e0f2c4e087810e1e15cc45487dd11ae110c2278395137a199c499855313661ae439a843123b1199e05f81c2872b5864305961929ba26c441885231232083c1e589c10f0215cc453886d136e03842b58667132a59dc1e383c50e4226841ca81630f5a13ac0c889b30aa624ca333c6d50d6d110e4188523123253744d8820f079627043c08573114e0f1c1e2886d136e1c844d096190ad653543638443137a199c4da86cd132a1c0630586b78f2e1c02333c6c72a85110e1e183c70d961b244ca8e7713690f2e1e383c510da26dc39089a10ada20c42918919041e53744d889af2c3203841d087931b321c642a889330ef214844d980bf032207a40f983cb137a1e1c08081bf00ea04d40c243cb8da613ac4da43b790da26dc41885231232083ca6e89b1135e0384015801f078a0f1c43483b7088a0f2c3c0844287972464a6e89b1135e20c429180e1041e21a41db84490c6a111443689b72c3200ac00f83c5078e15cc45487dd0796110e4e08d990aa2033c4d9849b1f990f2e1e383c50e42268429181c31266154c91e89b30eba4d8430584f113790edea6e89b1123203844d7820f1062148c434886d136e586448783c1078a0f1c05f8933278a154c91e89c113661c2c3c08573114e22a443888d71a82115c2e68667076e10fc89043b78cfa0edc1e283c708861cd41e584a50d721adc3f691fd11861a542f891fa90db20c42918919041e53744d889af01c2103c7d8863510d25a7c224486990d221b443888ad2b1a115a7d8d4dd136226bc20788310a4624641079619078a3f3cb5f8573115a19644ad80c11fa25a447d856bf8ef61e1c9b0860b13793f3e015801f01a120c648c89af2c3200ac00f80d129ba26c41e28831136e149c2078fcf2d3f03044ad4831878a0f1c39091cb28ca14644d0893303ea1c649c889c1052e20c2b48c2c5297d5a3e27189b4acef4f9c4da562d870a1ceab0cd4dd08dd570620789aaab1f02fc12354dd8cf25372a85c9a10e1a53de39089b6a9bb0f0c1e280f508c952ee0bf8704a7cf1b4caa1536587860f1c961c16b09c5472e0cf94649a370f041e28fbb138920eea4b819f13b206744d181f50b1200ac2cb83c1078a276c96189b3138a257c157852706f620ec68d91cb130a4e4432b52c3a8324b0a168d4bf27ce0b42961c9dd292e07d4961891d13b606744d1819f13b20f0c1e289c508de1ec49b252c393b6525c0cf89d90b12165c96189dd138a257c32b86432975514e1e183c501be0384a29549f8e361d1242dc0f510b5525e109814f03a50cbe176832ea8a7273c9b2c85b130917f62c1858f0bfa5b728c2c60b2ced46061a793aaa2fb18fc34351778a922b02642c16b19091cfe39f873d0ef145d6ae08560a2e71e6c9aa517186960caa8b7c20b0a564cda8b5c5270a8214e4567516782d653728afc54304164dfa59bc53f0a722cda87bc6210c461de286cc4ef163d427e1a983ae904b16d4412508d8ebe0ed283dd2e50b3e189c4304e719ce22932383c7910e0d41dea3195bd00ee0b6283ac4b3072141ceb0c909f211a168c8455071828e061a0a2c213028a061a814c1ed030d40968389025096240a2838c4b3096a46da81ad46300ed2cf627884eb167940868c8849d232d407681a84ad205d406e27f8e169fcb15842af8fbf8a1613327d5d4970ac1305e60b855e9a57189c6954cb78b6232da7d4cc2109e2306a794cc2109de3072792c14f212d3bbe35282ea9ce3292c2788a469427359406a4a1194260ce450841af835e045c0a04e5d893e3efa6ecc3651bb20a7a695cd2b055602a416e43918b6a0e421a1c343075d34f6105852b0ae534e63138cd4920f0384ac748b58f264d8242ec16927c9092635282488fcf4d9409e46bb920e41b415f8f9682eb1b7c0ba46378a1657522bfd1a921b23eaa288c05f0a21005624f8014813b10fc04e90f48a2309a403e44c58856527c240d441271e109a0b0d69f10b10486055845f084d03f6288965881f7097497b806b10c102762bf84810872)) (q (ReplayFast.packedGroup 6 0x38405f810112d61e0420789fd0aa227ba493c3c30782102c03a892712f202fc105878f0202036430c9452924f00942c89343012a0974488835b2c99110e49b8667036613ac27783c1078626c449f840b01c60b84291844326860254654892d124e070c19b890c8887199c27784eb126e148c1e3844309ab155c6cc84d48887199c49b8443036524fe2c4859713be24fc2ab865a9363199c49b86950365262e1c58978872b0e4c1cc8395131526be3c68688934b198c33289d329ba262a4b1c78b0cc6258a49bc9370ccd26161e083c32976102a487c0e101be243a0d9c3c107860f1c0d989a5135610e44d78fbc83670f0c1e38985036610cc7eb84d31f9526be2698fb893570f041e183c5078e26da4d2c43f086225aa4c2c3c107860f1c8f084d323ad25ae1e183c5078e3f1c2698fcc8ccf4d943334963917622bc69e466793ca18644eb80e305c213c44f4835b0605127e0ab83530601038e9b280e3093e24ec722866692bf471c24d91b68ccf084c4af92d30ccd257e2ab89d7029e26ea49bc61912bd127e071849f12be391449b495f939213ac4e2493389da27d248fc9f909d6278224fc3c5078e21cc48f849f092e13ac276855913ea27e43908ca91266269a24fc91f01c621cc417895f12c6278424f89de92c7038c722882e92bf13bc4ed89f902a2084c0e781f3033a061c4d3835312670dfc0e1491f81c620bc2ab891f09da13bc4ed491f878a038c41793c50aae148c1e083c709aa13ac4fa89ed08e632a40e1891f13e624cc20789d308d224844af843908623ef24afc20d078a4f144f6840f13a653744c580df0cca1e342cd85890b2e164498c80c112d524ce1e083c5078e476c7e684b11381247e1e283c708ce274c207913889ab0f041e189df13b6276465481c304221e3c26a860b081611b423380750ae624744e788ad01c24e9a26ac1c30f1e08444ee92c5114e22b443888910cb2237448f8933139e4f0c26a4933838608444ee92c5115a19641e083c329ba11a44c2891d0cca037ca2f9572923f103c4e794dd08d2261448e94d70872370a417c93d09d61a0e30c8938893f32a40e1838912bd06ce1e183c5078e47f426991ee81c7127c34184ef09da148c4ed89b3105e21cc4998193036602fc490821908d2024cb1a89d301c6262a439c873135610cc4d8482f89de2722341c49f26ca2794278878713ae271c4f2820b035a148c1e283c70d0627ac2af8721105e2692341c20b0a4615444f18193135e247c234809313a257acb7b85e908da1d544f386830c86258a4d7c55113c6064c29180bf135e06fa658d2c70315270e258912293830f041e283c723fe10cc8f149bd87820f0c24d849d09a647624ddc3c1078e4c9a24fd365078e186424f89b910e626ac4d88433138a126c25891c6937306b41e283c71376277c65481c306fa26e44d149bb835a0f141e384eb13ea32a40e1837d1372269a24fc1ad0a460f141e389d713d2279465481c3093e0df44d289b98e42156a24fcca903861e3c24f89b913c6064c8b749b984160f141e38721134a064499b449f87820f1c24f84b3235d20be4d7882e926700ac2cb83c1078e24cc2698f751f7a386c1c382b3072a0ab47c249338056165c1e083c31f723dcc70d82b3070e24cc7c149b7a3b6134c8ea49b187820f0c1e389b093670f041e183c5078e27b43908551134e27244fc838510e626ac21989b1a35e134c8d549af826a4cba4d5c3c3078e3ebc2698fb2912702fc679487387860f141e391b909a646fa30cc3c1078e264226ac5090a0a1d54269845281c7103c1cc8dd10cd6038c439861911261354282482d905a0daa4d0c1f90ef126561b282eb24524b6a4c8c157099925f60ab84c892f332a40e1495b8056007c6584933872a0ab2325c6150862192a48cc5b50469243e4be94dd138523c6332866313aa53744c842bd8b5a0af4325908911ed21b6953807c8f631d9c3ae8702842b030408141c3842a00b4012802b003e11a44d587b1136e070c4e082d103e6113c2a889b313720f0c1e384eb2d1d1ec64d889b9038627041ca89790056165c293840f1ba2372443988711342224c45387b112660ab4a1647b191e21d3469e42159372070c4e0886d089e26dc3d880b5072a08544dd8979123200b4012802b003e33cc29389aa90db1ec405a8215137624641ca89790a4633cc4dc47b1937208544dd8919072a25e4436852319e624640e189c1078e1ec44db8d99121d1ec648c895b09fe0e544bc8215137624642919375114e4a5c9668297038627044d7855b0f6250b44d0495b838627042ab890f935e02fc499486d842a26ec0e189c107820f1c227886d136e18d44de8525098e26ca10ac02d004a00ac00f89ab042a39da168c3c5078e4f7210ac9b91232083c1ca8979078a0f1c4ad80c128060b443e3829910e226846e894f68387070c4d7864512b5070e4d782151376070c499839512f2243c8e589b7132a229c4388dd11cef119c4d8490f8e4e243c27f8559038624cc722c15b265d26564dc853f0f0226542b9490f937226bc29f890f078a0f1c4db8721134239149bf838312b539164dc821513762656107846d1231199e0a781ce842b19f439396e50cce256c4dc8e770a4626f40e18933042a0e544bc8e45134206744ca8151039d199e393867d2dca26bc4dc8e770386) (ReplayFast.packedGroup 6 0x1ae49dc4737844e08ac9d846b98b16166435c865686d7254c1b5897706f60e244ba88b713251ae61b58977045a00a42cc86b9125625ec60396892b4611ac4ba898912fe10a43c78211278a261c0cb87132ded1ae60d68b7087671504a254379845a43ca1b5c22d04520dac8b8897286d732a435c898f04360d4c6da898d0f0a0ecc1bc89751b36264c38789530c821cdc47d882b0b16166432a88db06d6443246dc22d044e053c180436b86f225d4114892b06d60c3c85c46b986f225d44a983830702264c9b8892a87670ecc6cd8992876732a41d9449f82ae0c1a1d9c22d044e263c35c849f13050de6116822b06e207a41d98372835306a41bc48b7845a08ac99a48738f124ed2436c78f276920ee2ed82852629205e02185b12a011dfe00f87672ce232fa39cc1cd014e4f5239ac579116d1c9679c88168bef172c2d482670bed1c862da93e88dcb010c9b346a78f061ce41d346839dc63cbc3538f508ca700e47364619896212748ef4499895a12ac24c91e28b3748ac9a04597841608241038a4286f308b4115872506f11646290851b0e32158228ccf8f224210fc89f44d58f1a55d2239c20f280d113e3cb95268887053c0ab855a878f1994b7995ec878b030408243c3a15642021e0c5e90e090ede01c886c872b4534432913a86331d9c3a242d19fc23f4c8ee84391f89070e47296148367169437288ea8213431482e82b72219038e84693cc805b1e6c9bc402b9596239200fd3650c3200ac00f89f9005a0c644f9402d805a00ac0e189db003e27e41db81b301c5007e015801f13b600b449e810907820f1c22789ed08e614c41684319803e070c01589a513b600b41e283c7076e1dfc1ad831913da1ec428c43198056007c1ca802d127a04241e183c708e636ec26b91f08387186401581091266276a015c109003e0f041e384eb09de00ac4be89de80570424275802d0d060424275801f0056262c65481c306fa0c643c88619293e268a18cc1090c32247a015c01f078e0f0426383190a56110c105810909d6247c01589dd2b8a2712221c10909d6007c1e183c70c3213544a4835b01ce366c36a81c3132e0cdc8cf84d323310c6608484eb003e0f141e3861906b62764a32851925ae10249714109803e0f041e3810912fa275a084c9e5005a24ec00f83c1078e14f408482d1a3be12c49034109805a24ec29e801f0782126c24e91e681c7007c1e083c72cb500b600f83c1078e472c722802d13c6275c4f28525029e596a016c14f003e472c1e083c7005a13ac82089ed08e640b425791de805b007c722883a80571e04294801f07820f0c305846d0816247403a8467041e392c4e7863501c2346c05a8100804b410481784992059007e9b2802d01c6042401289f3003e27d427689db00560434af595a92dd100ae01280e302124d9401689f3003e27d427689db12b64cba00fc02b003e13544a782d11242033c4d283950ad20f141e381c7088632a44cd81c30d9a1e341068337075a20f441c882311720c6438582e1247a0dd44f68713134d0b4626a894f134a0e542b480932bd653ec2f4899b19521b340e1878d066e1a2493188db11c61c2c4118843063257bc1d382e106ce08244d3893d038e0dd2012c10926ca00b427580250c322772012d365005a13bc07180b50a460f041e180250b22102c03a8093048e0b42012c78b0a4613542cb80932bd6042c2f48ca9004a070c3448211286a23822cbc0b50a4600ac00f80cf039a110c65481c3042224349628335116606244218075048e244445889148b234d9401681092dd256a43294025812611a401285910cbe198c33288f113021354a7d825d05b9042607180b50a460f041e1846d0212165c305840b00ea32a44e4891b121e070c108878f0201165e08489c926ca00b427789ca85a34d94168802c821300ac071801f08da033c722810885a31cd44904109a6ca00b407180b50a4600ac1e0801f0786033c0e5941703860b444ed891d04221e3c32985730c1622b4205865900ea0422168c0e30056007c06781cb282e070c0e381cd26ca00b41e083c309d613b449089f50c161354221840b129e266c03a8467066e274c2cb80e113da4ed41688783123d165e1e283c708e6103c4d584b32071162632e9102805b162407181cd005a070c4f2932f1952165a2c4d55701c5110e0e681cb230100b62c480e307820f1c4f286190b2e275c26a835b129600b407386d510620cdc4cc402d86b62794291859b005a0f141e389eb088624ec0e681cb0602460417b87210ab11626071858910e656a494f487393ca038c2c4859709aa4a7a418d0210962126c8d140e38c32038a417c213039e199e0f9818688870e2ca2540e38886038c32993650b2d194e27584ef13bd165e4eb84f113d1135604a883081c732a40e186e30886038c26a814f05fa26149a1860f0b2e13ac49c89b910e627122cbd3e713ae252c49d8999066e5c1226ac35b01c65b7c9a244438c32110c9b289e48887276c1e083c7137a270c8a440e387820f1c333893701c618644ed84ed264e21cc4dc814f127906ce305898481c7199c27784eb126e06cc29185890b2e0f1c0718653088613544174443926e199c43984ef07820f1c4c889b881c7199c27784eb126e038c170852307820f0c4d8840b08ce11b403a84430416249c4ef89d51246))) (q (q (ReplayFast.packedGroup 6 0x100c158c6fd1bc210bc6eb82b107ee376a158c2b1080a331a158c9a30dfa37846f885990ec61dc42b889a71a6e07544c5899f0dfe11bc07c86f50ade15b46c98d850dde140415846f580c201d43d2803700f61bd43df84d31196379c75249a7826a01d44d2c1ff03e206124d1c6fd1bc210d46fb499b8f7a177237ec56d0ae2559437e84248eeb16f432b45998eea15c42b68599084a37823bac77508da266a3bac42f086a1dd43b18e6308061a6a4cdc42f086e19f42918695134637c467d899b134a1e946b849a59be20fec6638d710b5217d4b5788ca934710146eb499b83e207e428181d301a516664cd86250b3237824d0c0172a75267623680d28b3310dc67d899b0b1a16542cc891d0ade15b44ce846d1afa0fdc24a8ddb1bca14042698c9f0a7e326a4cfc5a50b52364a4cec42f1bad266e3b186fd13362674748842f1cc5267621d84351ca9266e2c285990b2a100c4a046fd8b1a15b42b89595253a109c4cd80212b221bf44ce84411a1e349468b85ab0806004c6f8499d9336148c6908403040604d4265499b9336398c2208d0a933710ec21e8d20933302b40c0963e932f183c382499382ae547a4c8c6a50b561cbc30b86c311ca494c40c8dd8931f0a24967498d8b6a01142528cdc91fb16c425b843b0e5a1e9c47e498b89864d424c4d56105ed261e37783cd130b213442488c1118a491a4c1c0bd28f52606220912892ff14fca25497d8f161a22449c541112525ee24184e28fbb1f74b3f497992260612036c07100d925de3c593ba92eb02f49e94973a38610d48e447958f2a1d124b8c0b10c620ab24b6c2132646073a079c0f3005d25ae3bf889892d30d1c9d54965870e512a4b0c213029e06124aec0c90196244a0d4c553033e06a2481c7830c8a0e2448140e781ce32fc37d892d199d256e0c9820b288d2566107937c88d7029c02980d10b7a1894235865692af0004006813e92ab1c643a149538ec61d84120811d040a48540b489131aca097a4a8c0a32b65253e26093088bf714fc8be45f98bf615d42fc45dd806a01f20a2c5dd2cdd007e00f81449297007c83d45fd803e17f24a4c01f28cd077600f81dc928b007cb53471d803e1c724a0c01f2db9068e00f81a2927f007cb70493d803e50ca49dc01f2ce11b3e00f86ce9273007c9f14937803e594a499c01f2bb124c600f95e2925f007cad3492d803e3532072c01f01c924ae00f94b0924f007c9f74923803e51da490c01f24dd247e00f92e4923b007c9a7491b803e3b9248cc01f256d245e00f928a9227007c9114173803e05ca017c01f005d167e00f859e890301dc24096432d0523c6356850d092923ae352904891bf1b4c38148b78c161b4caad489b83ee26821bcc58706f11cde3c188b68c3312b430c46c98cca26ba20cc43308311ad638c95e08693011448c432f86920cba28acd311ad911ce01e953e8107059c04143c3841a57ba078c01f05960c4c0784101841e04021bcc58f2b610da62b494688447088c35a43338a8e1452188d38f18690b3e1e1904b20ba09a477642cd8b5a191a14cc4b30fcd08b67c082b31ed9063e0608643263105d63c58472819b1b4c65f401d803a08b4113814f061100a6a3f929905a500760c7822d045605d499a8313045200744ab892912d20644105829906f242b41b482cf059a0c444aa802901990c4618982cd059e15941cc8243062225143c786c8853308b41158175266a23ac066cd9b12b100a62b28313073208b4114878f28fe210441c81e7066622e200ec18f045a08ac0ba933506260a6449782270052007439b838705660ae44cf92cb019a3db239bcb710e6d1b269ed8958831f05d4014801d0d92063c9658913019a24a41158f81017e25720c7c6c9045a08ac0ba9335031e2562364c22d045605d499a889b11be1b244cf48df845a08ac0ba93350052007446f80cd122e3e0244dc22b11360e0486348dfa59605d244dc17511be0dec44d48df8456431a44dcd9b12611b26116822b02ea4cd40c7c8eb218d05d60ba82270456301c9dc4175923a0d5c48d8959062625140c7891b0b3a08b4113858b0b3208a42c9822b12e2255c44d8783215a373c82f90c704860b3c1318955074e05d441c896129aa1b24b3c896c913723c44ac46c7833e154c9cd43338d8e0cca353d4790ae506a61099580831f246c116822b03520dcc1b8891f0e16063c0ce86a7137e25444ce89f112820cdc46f889b0a1214d44e6489b9136210c93989f691bf1a9c4a8891f133a0d8c1898243045a089c114822b215a412c85290a925b62024929881d0fde237c85d46a7845a08ac1b8819d0d4e24a246fd24311bd1a9e48d86a707162562353c31312421a9c12189449243247c4aa46a78452089c827822d0456429c1b8819d06e61c2c0d48363123625644a2896512520cdc29b82091c661a9c9fb803d0b664af475a491f845a08a4115837306e21d9ca42491d844e08b41814917925e02f448b436b84ca3c32189c36b045208ac9258312923708b41138353060524560b580808d731e2c3319385297d0c4e1b586b9122a11ba188c36906220c4c9904915845208ac95a491181c24ed2487c543289523ee24a84ca91e30dfc4ab48eb91d624a41be895691d70dec1c3892e91b70cf42f784d4916f0dfcb3346b981ea19e4b35436b86d6254c113822b0e6e) (ReplayFast.packedGroup 6 0x29da603c6af06113016052856f039201bc37d4b71842620a259ec5bd0cb52ce62e48acc838b390437781c510912cbe367847c9657119423749858dde12c44c28e409633014c0684add80a648e2566c5a716312b2e0c0817b0ec52afe0c0817b040929663b180d094af24f41024a518e5a1ccc88e4a43922e1d02510c663274927f6489909693f3288c5108339145d27de059802e93eb16cc71849f3a94a44324f8c17309c527be44584f293db0b0c30a8cd893d702bc055870293d3185c91749e782ae0c124f2d6450759278e38e851e93931a8401741c5918a17e2033c04f02ee05f43b189c9019e071403349e1847a196a4efc39f02d208124edd5612ba9275e0a3815301e103a610c80e9040927560ab951f061634fc38249d1868e50224e6c2a1034a4ff443049c9803a1d8c0278927019d26e60b58186936703c416f49ab88b64d224d2c06f00d608124cfc273072126662d292268493169412449638b6a4d62490c4bd072124662d89368914b12f445292d11b0d02b6056820491670d6438247e7a0de454c1398f1c86c30d840c44101834a0812036c10100d9051608081448fc704044cc40e78202039a3bcc10121ed1cfe080873e803f040400f477182025a6a3b5c1012de913a608084e88ec70404adc474782025a1238bc10124251c26080968a8e07040482a46fd82021c22357c1010d5d1bee08089208d430404a4c457182025072033c10100cd15be08090948adb040438b456382024c42281c1011c85123e08086fa88fb040448c4031820200c2235c1010ef10816080820488a3350cadd444393722cd21fdc20906fa50fc99c420382025a1495f41ff814e11aca8c41f98b4a272436041f195ba1bf20eac6f325e50406221840903f237ac6f881f1020233b469b844303f237ac2b7856d021a11440698d7d091d04060f881d513ae37c42d383fb0202134c1e4844303f237ac6c2810d008a034c0d681cd1a6e30443f341f187f6040426981f91bd607c469b820319da345a0f8c9d707f6040426981d513b637c4716884d118207fc4d289d71c5a21443fc90871bfa275c1fd8e2d1092231442688c10b4e040426986ef26ba54cc4d987271b1626aa0eacdf107f6040426b84d313ae0f240ea8c111c5a214442688490fb2230446281f103fe275c1e481d51822010c2818df10ec61dc437f847d1d4a562470e8119027d11f64eb83c91822010c2d385630ada15c4377960b13661a8434e847d099a32cc63c8c931922258c3f3447d93ae0f2460880430ade15b4ac48495022605040da899e83ff345cac48d252a6633fa0f8c50303fe07c40c381d51be2110c3b58763050e4dcc3a1845193ae0f2460880430b4e07e46f5856d0abe06b43f343fb93ae110c4e88df10b4e1f8c1fd847d13b6343c2288d812da6075433e804307a6212446289b31d0511f61ff844287f7274422183ff1be21f8c4ed845107f63602228cc0513ad0fee6f887e313ae169c01f89db07a621244628e211c52213446082031d0654cc17c8e0a820327542288101088610244eb83c9088637c41fd8d37040605fc23e86f7139a1c0a23ece2b08fa340a381c56f02ae322a1fdc9d70b4e0fec1e48c111c5a4cc43a38846850b01a414293c68abb090cb32445183f21d8c2b787710ae231ec2288703066a0d544868c2a88a315bc2b88c7b088607e40ff81f118fa13c43c38093012a31d45288b2b02ae083c0c3857306a622cc61588432de10406228810113aa275c22181f91bd607fc2b781f10ada277c6508093012a296459c89e1030e33b40ab814f1912157424d8d9b1c5e0cf461d49e1888601d42b7833506a630ec3c4891093bf110c03a81ff0ade07c463284f1012631545248157030e0cd41a9886d183927761c5927693b7275c1e489cc93ab110c3b1877113a904064eb81f91bd607fc2b781f10ee215b4219840f02023274a6f93f50ab104062b7856d1936110c03a81f90f0e04040498a5693af275c6eb49d992d20bda4ebc4050885275620486fe93a717443f649d18812110a4c6c6a3131926962d390511b0a56246c98cb71ae9110e0fc8deb0ada110c4d249cf8b0e18424e6c1f91bd630444e68e671ac6126c6768ea4939b30440fc8deb096212746a38ced1cad272e01b941288ef00dc13284769393492447349c78d4a0c3c5c687ab1b112716ab5859e937f00dca5b92ab137d270e161843f0cb9270624d8824937f00dc02f826500f926f614195549377009c15749b9967a2d1a1e7c043079d26de2ec83f480c7134c031954129d126ce1fd94ea9363010c3f3406389a6018a4d7c03d209119ee2d9867a935715bc2b68e192ace3a824d3c6c30afa4b024d1c0270929267e72694e11c05262e7bc80431d251e9619e8d268a6f2b4456684ef15a90ac62778c9883f30ac429181f103f255fcac0853685631e94158452fab962aaa292cb290a522c82158c2b10ada14946338c6f0a5e31623d2c5232afd14963d2853b0a4a31aa3d2cc5f0a52315a29bc2b10ada1bf46378c670a6e2b0237ec6f5158e14a455f46f58a56150c63545998b3214f4afd4599957e149455d45018b2a161c32b42b185621bf46f042b1885e1bd415883fd1ca210d473185b70b3215bc2b686570b2a1e949898e570a022cba3d2c2b1086a10bc37a8e630b6e166432b85950a46133c6d184c68deb)) (q (ReplayFast.packedGroup 6 0x256a481c5331205252e00e894a857b10fc15e493f803a24fa36ec75f0db933762368cdc914b010c45246f58a821bd240bc4bd102d2526a67894886f316541bc5095a12e371a4e6d0951b8d03b607689cc93a305a44e8408f8a1612fc2c2842b004e161c2494089811e022400e802ea2e31944327916f803a167a2b1c2410ac50af630b82bca2d712a4a7f476b87421daa009c5a50025241e1078906a2931504ab84cd98586336289dc2752d2d4076109966c8a9741142a58ad09f07055c5cd4d279fa22e0a5becf8316f924ae49594f91a4d3ef67de8afa9a1f418489482c31f152f8e687901c92570d1c4954633803a18ca3d2c7a517c60cec61b51399e5230923f1c0a90fc5448e4eb8de4a1ef133426785530929309e61385431555431eae18781188d430e00e8927198d12e63cf884707a5128e25184b923c542fe0109288a16b15842af850f0999253e290894f13c524e6ac98938a157148425f89e2a14f152c570854515a12c1659a8b0516212cbea738b2ea1473ce4102412f825e081284bc11d04d2330a84ac11d04c635b2846cdf3087e33da62acc5518ba13bc62c4a97956a0cec54b5081ac7a42d283dd0ad04d6446282ac16b28621dcc2434efb9df647222a5c5470a9632521d4c783075125563a489550ab5413e2ca862f0bae11aa813d02725c1146e241851a8c67246c3194f4b9e963b342188ed49e9710fc2198f4aa0973c5c85a826520d14116a479044a093158428684cc9ccf1e5c733504585d214ec29e8ac6956f14fc2a08ab6a0831e04a644401922a05ac200818aa07f1b4c383491d8ca21e4c48e89172845295652a846a8bfb1e5c2fe503982d625ea814c6cf197d03a642e8219134a03a4944436ba0be0dac8564fcb9f962dfa3fec2190ff91b7611487670dba140a813c76714a9109e0578426a0433f8c1338fea9fc32e4c5c784ef17153f667c08b9c9faf101c267424396ca090c5ab4fd384120eb27e8ca8d07162ef25bac37d16e927561ad89d49f9f053ca8f4fcd8e3638b27e5d489176d3e0e542838b17553bee13a826b1df52e6e5cd8f83176a13b45d24f839f0613ac5d44b9b97422e6c5ce4fc782a6051c0174fc5802e4bfa7dec4ef15e53ee685f8b83066e2da27d8c1572d813e3e27796e315e5179e36e85e69f0b090412c8563823a158a7c1c4f1173713bc5cd4f81a972463a1f9c3f107e6147a537c5270a8229ba7bac37b070e2a827b9c2ed06e113a629f84e89ed70c2424893269e73068cb5e4f2f8612522c17b4ef984864e32772c2ed2a5d14c62cc8c6718b214c45604599a2d6166229ccee314ce14e45354ee38a7a56da752c7892bf13a8659f853514e1114622894b289d3152c538448789d253942cf416f82de121a51fc59f0db71b6c51f4c8f8ce6323a749d6391ed906360c68f0e80e301c4748c16b07e939962d48e649d0700c435084cc98072c4c1c38a708cd719ac0144aa9922600bc0188186953f300c5548a9f07062ada73bc06100be430a733d2ad0d35398e67b8df3058635b272bd1d3236a409c65b91609cab109421385850032035a728c54112193936862910d05764402725cf87221a0b148804e45a5d644a2721d05f223209cc7864e33a24e43ec65b900e8baf175c3704aa986f60e245544b6d96da2fe41c18c269c633e2c15c90c898070e1c1c68381180538be2ab84ce9c5b1e4c3a14e2b9b520aec6f94e299f2a0b148a84e1d8c1a0a52159cda9056635b2116d3b1045a0afc15c90529c07541c7014e198c9e194448b8d629c171aec82f8f890586446a701cda9290633da6fec5a71bef168c89441db8c8a076a6f8c0431fc537ae62c890d1835379e2d78ef89bcb07ec8144de183f6048c16e4ddb824606126ebc3fd1ad1262e25e898a8c6718cc2cf4d939b260a32243c48709c53746aac855e9b7706246dac1570885368e2d885b52b9e428a6ccc0a708c9364e2ed8716925f054c4974d8b8e8e13324a8c04f12a136263b981fd09cd1bfe36786fe9b0b18942324d818f261a6a6bad4810c4e52743f147258ec60352036c06d07e9110e39284429ae3269412b4c798ac61c5a1a2c291052a0d1463c4d638dba11aa6a6c06b04b9351ea31846e8533010c14c4d438f66102a384c7910e1134de23585630dba097225cc4b900491c7e311871f0b3d2956a1186db0b3d28fe1f885e6946f28fc52a8339146d34c62058467269108769d98761043934ae37b8fd89a4f0a942cf4d2580a248e2690c6a12601346eae3903e9a2f3d8c7b584311ecd343e25984b5095e479a685c5bf2a411b7636e86d90b3d147e38e81a30a3d18b6316846a9a070a8c2cf4cff9a560b6267dc6270b3d0b5616583130742189c16a865499e71f7c2c2929e99db007448b8c7499bb0244acb4ccf815203da64dcc9b0dee1bcc8e84cc78426073a659c7650eee1a6a650d5830281327e32d87150b3d326e8c686ef231509263788248938b1de439f865a8e470ddc39189c4926f00743c989370e850c962f18324992302f45554c8b8f264a9434d4655965e1952644c241023a1abc1938c7d8ef2167a63cd529081531d63c8874298d70a8c4e24c5780a252b24e2c01d047a271261dc1f503da074a12ac255005d30d60e581c7040930ae6158389070e2b5a615cc39071a2ab2602c0a5180a4f52608d38f08dd299653283870712) (q (ReplayFast.packedGroup 6 0xbc46eb86c504a50bc616a81892daa00a4178933d0c2216e423e8afb15d62b9c19c905d18d2162223ec9f31a1e486437984b102ae2cd2092c12505e10ed6115804f014a5424489856e85e300a46dd42539f7a2bda092c6050bfe11b411582d503125b54014929103de084c09282f1076a5144b7186df04a618721dac40308ce01dc1da8afb15d62b9cafe8aec876b27cc28c8b0285e318142ff822b0c4e1a4c346859f0e8e409a16ac18900524a4c6da42cf87fa2caa074c1ed270101ce5088a1c805300a43828029031201cc1148451259e0bf402a840b26964a140a7814702ae4f5c97f802f275a3a043b78d650ac226048e191bf18b901ce01483b503123bac96782fd00aa102c0a7815706564bfc06b858300e658c47dc907b0f4a4e2406982751c5101ce041926708d23a42014d095059e176c039860b0c0e00a407486d524ca11f40b840e98bb64bdc93282d501f500a61da92d7212a0b3c2ed80e900e6148442e818b04264dac01081892daa0bc41298e0b0806182c0c582130482062496b86d90f620ddc8e3892b02ae2e7c5bd8b5514522e74b0f80df0cca00a236cc32f05510bc61da82f108060624b6a91c71256055c36c492ba71209bc83784b120c11b665b1833716f50bc616792d7212a176c074852110ba062c109936b0d8a0622039c2cf0bb621740c5821325ae4254074852126d601cc01081892daa0bc4b7592e70db2094c6b482ad24363e0a36cc2cf0a420bc48ac85db076a4b5c84a80e925ce21740c5821326d60624b6a8e0b1f72471a178c2cf0bb6217411486050db219cc48d82f104b11b6634a82cf0bb621740c5821325ae4254074852126d601cc0c486d91ad21b147c146d98a42119c16785db10ba062c10992d7212a03a49b581892daa0ed407d8e0b1f72100c33e80771f462e4c53f8b8f144a3e1c8869103220e02ec2788d228a430b3c2ed885d031607b40c49681278e148430392650daa176c11488610c3b054c4954521859e4f1c2ed92d7212a03a436c8c11059e176c36c92d7212a03a497393c72d0221740c581ed04520624b6a861d1c160ff46b48b9b0a42248a36cc2cf278e5a042ed885d031607b430286d9080639c236cc6730bb608a4349894b19121b649eb4e71a5ae425416785db01d221740c581ed03124f1c33988610c3a5a0473883fd08ce35a403b85191fc139c696b9095059e176c074885d031607b40c493c70ce6218430e86c5adaa382a167c1892daa0b3a1dacca9252606241da8f828a4302c48e543b58436062c0b3929324da062496b928d08a24b3c17e805508164a140a78d9b02ae4bfc06b83b50b06161c3ae807125664c2429083750ac211a40698ebd1f761b147388531017a3bec563838315414a3610d818b02ce49b40c496d52d020b3a922ceed1c363c3a8c6c3772a1945662dc8ede9eff030c06089fe85bf19e407a82de9d8b502c2cf4ebd9d8a3af413a82691efd455e26684cf09ba45d2887c3911dd903ee2ed80faa1e3182c382509188d605143704fa7a25244441628f8a9efb00341e74f359e363bb41618ec08e1305c4848870905ed3cc601c807899db4004881910f196e43c2362c6c519da0b148c684b1230d1b1679882c50d893b167d38ec504da3df2799c12b05ed3cc68c3918d1e62326c79991568d8b469479a91950d8a46a24f7c84d0dde27ba1f9c3f3263533b68d484b123291b1692286a522b11afe36285770d7d1806300860719d94a2ea57928d19c549de02a80d6a47b172c3f64eaf8ffe1ecc27084e30bc64f92655d3991d5d3006a818caa95a348f46008385188d2a8e5688aa318720e145fe4c0da68e1d12568caa307160df4606433386662b42937c1a3084d498e5bd890d173919562db86010ca9492e4488504a49312c424e91ae985730ac923cba316f60e2c541523d954e2ad2917c1bb036a40ba282c1930a09143e267850f0999346e0d18520825f2094802412b825604ba36dc6db122d128e8019111223a22948794025acb6009425d84a29a2f345c68d8439087e40aa212c62d084948a66bd85952e11143e2878494a44f30143779602a447157c2674981a4463e2c4c09124a447488c21d843d1f2d488e8a6843f1f25477e03b8519a3be146290ad05f104a4442909c4b320013efe7df84ce8c5b18a431651ffacba142c99351b9a372010c01f8f5ea3fb17dc2d4943aa3f7099c85d50a9866a1c12475c8eb215111f600e847c824f049c9fd4dd19ba213328f8d6eb2be51a2e65f8170890f1a2c24351efa62e44a28f6c3ff1655358e1cf8d62a38f440c82e91c71c35478e1769610a0ef41dc8eb51e1ad8e51028efd1df284a3e5a8efc43108723e2a8eed38f25de216a8cfc045233d205e719826b102d38ce7199152902f42a48578feb102e42ea8edc4970d654766b24906ca3af5104b638e0e939f163c4e751d383ea21828e8d10f200212f488151cb90b611ba8e1d1c32c9d471e9ce910ea38712c4256912495472a8c56b837f1559463e8c79126a37f592c88586ef221d46e67c5803b2009468e7ca906b057e44628cfc03f1ed946662b1859ea31f42bc1339060a317317458e85ef18b546066398c2507162b12188c5e5062145f65c88aed0bde2e4a84bc3e30fa13016895914108663e623edc5a70fb60f4a30ec61d1809272e13989ca92eb0e1c4ba495b8a56) (ReplayFast.packedGroup 6 0x57442674d999ba620946b64d67821e5be439f92af0b36281a6a1cd4326f50b5e07882d69a472d3c5a3854314e933ae74190f68a6314c452a495fa492257a66ccdf9196e37124ebc9d7279d32567c491110866444a649d38f2882216a648c03900863b62646c6ef0d793226830912704e63c3a24dc49109360c22613d2d3218615824edd37b088516664c4855e8a5b0c244ed9326866716642968332956f2adc6134c87836a3dea4f1d3092ad2163c4f14c338cba447a618c24b052103ae8dc911d2232444407590f2982b07d40f681ce88c7118c205452ba81a14aa608d1c30ca9300e078886097fb41a48a582731e2d039607293d895a74eb412b85df00d61192567c46501e703bc0794ac985f60de2095c12b0ee128465378ea086331d7c18c49f7ac3a558a289c51314211b6e6188bc517fa372461446ad8b66544411c44ab8dde4b521f7c46f07de118c22d89f686e712ac1b946198e4216cc2d491ea8a631da436d43c795262ab45698abb15920f1c567449b8e8e4c2224cc49909350cce2cc83330a6112ae25584ad236d121e12087b3023a139c3af848686e35584aea8370893718648f3849b240d0dce8e684b123610dc61b983710d5a51525fdc5ef0d09152e2f792828a5b14c4296854715b10ba62a582e883574d2c12b4131826206aa5f6c0bf02052a9e50b80bf154d1dce3b3876f0ee629525cec3a108de117c42d49db93b6543222fc62508be428a582cbc7148e2f9c62e8c5b10262c72503cad515a62a6c5498a07102629aa158cc8d056232520acc0d302b2072452c49bb8c5e0dbc4dd87708f4b1e945824b639eea501455549f393e62ddc54ec90d171d27ce5b1890d13e52a5e54b833d066e2a725b0cb611f952db651580bf15112d8e52580bd15812d865b08c43071a2aca5b0c389070e2b824c1c20f13052cbe822917718dd2c7e6198bed0672324a4adc71312b52c363ef93b8922f2dfc5da833916c91d0e48b8742931704644c54b0996c62e8419c8b7a815b053c4b640a9815202b2573c5711d892b4630a93c0954f29ac59a8b091d4a2c42551c76327a928861498028837706ec5634a1188be08124f9cc91147926de7bf8a67017a28524aed11d22361cb488b493381423662495ccbd1ed9238e0589076904f1834014480d81e208123d8c6af06091cd653e80bf1445109e9789561084d1c265b692208db30e0c1c48bfa8d930f4439a8acc8d8b00a4349c60d05251a3626684df22ad19565358b1116623b8c486452b96462c3c5338b210a5624322dccaa3182a13c42dc46218606359c185461d8ce625222dccaa715a1162602a92fe8adf3ee4b17447d8906137421243cba4ea2be21d8cb9315da0cec5b041918322030c0608a0683232aec05e8a46829b10bc89f4109870e0f2a014c1090e0a05340148afb15ee11f40c4414d8052552c0a6926702d6110a0a6c189029e552c0c8810900520532178cbe905e1064610d83b125ea05c40c4814f02121c140c842f1a122102a0c8c1090052062496b82f10b120ebc90893b9016a0bf40ab91bf06e22d1c59a8b1714ea2c3429e819119d50bc60848029031215bc178858995ee2bec23ec15709e22bc2178c3af02ae05368df8b47143a2cd458b8a750a7a0e1c6de412582d635a4a72825c821304941788109029a0b54074801d24ca19541fe8d84829b0bc4074814d27b211ba0a6c1090b6e0bc409281892daa0b54074804f029a020c93382190df6059432b85950c42188c3848302829b0bc4237410985e204940c496d50bd203a401492d7029a32a4084938f08fa4f6490d8af715f2283c5758ae5041e1994364957311c2238c29187cb1086370c9db81bb2892298223ec10908d20ed60c48341829e034a084c1251952053417881892daa17a4074802902124f6490d8af715f2283c5778aeb0b121e2c107866301c259ec64380330d124a3c47088e310ee210c9d493b708ea55e4b7f4109824a32a40a682f103125b542f482d501d200a430e94fb0106499c16d816b08fa100c4db85b901f2042457c8a6115de0ed457641098dc6584c90781091c8a01fcb0487bb104e1a3429c944b06811a3624b8ee9101918760a681892daa0b54074802925ae034c5b88151277218722c4caf9141e1ae4577447d803a25721dac66322910536092818901d200a411585890ade0ed423e821302a2053449980b10c0e0f7428c8b23163e13ac58e461d95ee2bcc2758af088fb0494303818901d215bc1da812519520bc411596d5005211bc30e89710c62518c33c85db165e382c23e461d831200a409282f10ade03a41da846f19525b5420185e90a322bb45338b25161e1aec9d283fd275d16e657b8b4514e22c4c6018a211659162609283fd122911f657b8aeb141e2984b468afc85e3182c09242d583de07f40c54125824a47c434a8125831200a4092926702d636d2092c12503125b5401482d52336034c90d8dd704a50b5616a818900520bc423e8db485ab04940c496d501d200a49c882d50b12486c57b8f8f15f5162616a919b13390b5623682d5024a19f40c496d5005236d494885890426486c5308afb15d62b9c5078339221a41747c390c5017e185c66c458988da11f69009290824b062401481250ade11f4994933d1b6915be11580e903124f64933804f0a430294489447d824a06240748029076a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c6598157099a119c0c08087011a272464580d302ae133c1a38353092e05147f28be50abe14642cc95610e1203aa315c6910c0a17fc26784cd1b163f942af859f0c66120c3154953a3be486a319c5ff0c0a18ca495ceff1e1a3c744c88f088c672f942af89530c651db621d843120751c0e7a18f3d08723b2215ac2b520d51aae895839120dd195606981cb14b1179e328864f0bce1c0a313c2b31b9918769de931a8c3724ac7c54537934610aa1d4c389075105161ab81448a1b14348924531a21e3c3a295cf810a8a2eda286c39120d107168a78f17038a44920a2c35b0289109e55a8ab309de2aba0a5cc070dc231f20a2c10102961944327868f0d2e00740a2842702fe0ffc90e8c6f20aa05fc90e8347099e1d14184876d137608b45cd4427828a052c635842705fe1a5434b8467066a0d1c0a787451a86034c38c96590a55109e96e8145099e5be434a840b02961944327868f0d2e00741a394970f66034c29891c30b3614da0a2c14b0ca2193c34a868f0d2e119c635801d0e7a358c0a2818102fe021c04683ff243a31bc2819055061224fc50383030922156c68d842700ee08b4b0f8cce860713342a88ac9024e12520a2cc6b003a1a3c34b814b0c9e194439e8d630a461a54233840b0f66275c181814505fe0bec0a7937b2b46189c0698a6b045a2bdc2788afa828b358cb7c846b14aa051435583f51f8a0c22181c40b1ac6055c26683032df21d1c848414b8d2a31ac0a5850d02fe0bfc19a834702ae053c6a18c108a1b055c0a7856082970d1c2868c6b0d2a18ec9b1868f066a052c046921d18de0c2430d861d05e633fa30dc1d7243a133c30d91c30b3608b4541414b8d2a18ec9b184cf0d1e119c0a589d70426470c06982e90caa166c840450d868e1a542338c270fd218ec347869726c61434637818106123cbc2cc856098df060405a8e371db11666046808703021334093950f2a1a357476c948b13921662286c40b02965be4109850d0ac1309e31d921d25fe4dcc205814b002e006410983f50d1a309a230c40b030a0514230807098d745cc080450d8d1a133c28684cc980b3b041368f7a960f0ee41dd91d486b30d644cb4b058aca15a42b58c7a95c351bc5838c72954f021c4bc4a49949613bc5244a4f8a8615045274a0d9412281429f8a0c94d729ac5538b1c84bf158c12f4ad98dee39d253bc403080a0a5237ac5ff0bca102a274c4e9160a29da0f8c6f503e22b04570853315b10946a8682512a6d2f966e88560973b472437791cc960f51bc5718541195914362af850d21212c162a08b4895632acc2938ab0947f1ef4006807c8e070e7c3814a178ee653424ccc26b133125169b589448deb1bd4637442780ee109a4c8c2bb132117f67018e628b27164c2fe422b845633ea4a9c7192091253e11489528e3b1c744a74a07892e3daa3f2c71d215518ae315904e8e071e4c70c461baa0e35d22c4cc6b0e45121683d910088c72f94583445f81c21f921f7c61b05250c0e2428a3e859f4db414a83fd09cd052eb7c806c820311bc080840507ee1dd4a9c814b279e3612080c46f02e20b3c8f88d830a0204042df858925fe48749b9956f2a42005c00c81890816118c96e886121860d1c1f686e11acd040623782cf0a0200740808153028e03cc1f7817f02ee021c0be8dc106062e74017845f0e0647b40d2892d86623e921f7c157029e05c46cd82cf23e2360c28086350052102c19a834708c20fb43d993090dc2275c9bd8e83142d040623781711b360b3c8f887270a020074087830b06120cd41a383ef02f602340438181173a0404582892d140e48e477d4a07821e3cbc6028a06925b18d400e862527be117c79c8cc7023a380cb238a1682031334093950f2a1a03cc080802e87df0d1c2378171059e47c46c185012df2102c96e846125460fb44eb86e10e7e525c0698d66859f0d5c04a8189029e034cad49351028e054c07492d7125a16fcaf8956f2a42189416783ee925b0d5c04a80e90a0200747c1892d24f60b3a7c1c35729812d8e5b195f48a6b14d45444f7f817e28a24c3c5a50962261a0a5c05726a21dd4a9c814b159f189456746278c4e568c9fc4f7599265b1c8ee4f2fa9363cba77dcd7d01a650b417b4eeb937611aa036d2dd0816533403642bfa0de447415f8f98973b00741ff8b9c9dc740d44b84ed982f63b160468a58869b0d34b304ebd87da216a4ccc6f1133103c60788ea5923e2182750c08d194b021c01747738ebe1dca56fcadf0a6a3292748d2f105ed3a0e24c873f1bc612746fc4adb8a82563a501c20f14052b562a0852715b51c7e38f837695372a6c56a833915590fbe00e83ef08150cee19e833b146939c62029377031131beadf8c6e86430e7c190877889db13c42768c6294db29c453a84ef14d92b4e3d9885b15a535a61fb8d68959f00741fb8acf08dd391691f8f949baf452c78b9069282244c2595c3f71655372609489f0999f2fdc90a46198c321c8484785a52115272600e87e3199e27226aec01d005e1f8c16b452d892e14b264ad127104a41aa355c5e10d55301664a955f180a489c0da935d1f15251600e8d5d1289370e2588dd29b77086400e8db5a58e06140a3815301c9329e2638db509292c463ec813c942f2bfc5998a6b142e2c443328207273d31be6378535194d275e4eb82dc9b6b) (ReplayFast.packedGroup 6 0xc8439f421da1f63c24139905a82971aa400e834706ae4f3c96e814b043a1a5c34781450b7a4b3c1848c070e460b6c011873e843b0d5c0a586a9279e0d1c0a285bd0a02360c4a5825882971aa41ab835b068e007439286970d1e05141fb85bd259e4dec7ad92dd0612052c2e1933d04a60afc8d186ef282608720a5cc07029608ac28b950d25851cfe1848c0705ee2b9c978863a8e4b4f3c0a295390eea1894595432186121a3c34b8efd0642179c59e47238456178c77547099f323db47ca8f8b0dde27ec3ed46fb81a6056c36dd44f02891aa60ab93510289175e7b68ec104e63e522dcd38924890f2e65583ca80f701ec97c8ea88b23120c0f845218f0e14822c5c2ad055218bc940452f9f3210fc89545218f162ee2286ccbd225112863778c80878f1c24623838d15690cce25f83dc862332bc639864118e108767f18eed20de3bd483142198026419a0c5d55d170105e62978ade82e7150429a4165899e30d40b98cea82ab1cc4528915482234534397914e82172dac5c240e58b56168c8a940cb9d86027479640c989ba178435486e080db024c03680e50192032c10c801d029e25e2072c0931b7502460b29070810716bc9df8d4880db024c041806d023a07f410c818b2df20bfc2018dd31bf2330c6b684b1137d020e049806d2df208640fe818b023a03e417f8cc31bda39946b6406d8126039403680292b4a062410c808302aa03a449780a70316013c37d810b080605a494892d70c12180c30781110eca087450987690122158428f89e309420ddc2dc411180da00a4085860f0c06182423480e52b4a062410c808302aa03a449780a703161bec201816925224b5c236827f0e464c14b8181110c6a05c42808cdd1a42175c38e873f066612641e3911716c6587c1c386da82230444552932d173613bc2788c2f06f6302a088c02904c244448568f0d2226446c88e84b108625312085c06d005208640c5816925220624074808302aa039437d829302160c44a94410b805257a414a40e597fe01b6036840300da1014036821901ca042c0bc80570e4a0442085c34706b6039403681550d660d5c10c818525ba042c10c818502ce53340aa825713b5042e165831302d208649ec876b00a61482072c15500da4f3c08596c10b16226a036c09308da0d5c036835b2dd6273cb73834708d2055410c80e51136042ca4692872d0214340bc895104091436a6692dd1a4216442ad8333004a412c286489b843236d2072c21925425b54b10406d88d20d5c0aa821900da226c0bc8153028e007439280e491370d1c6a1835b299a110a036c21905fe061403692c70b064a7a3fec49d1e7d1c0e02f89a288bb3d2c381436b88ba02bc1b5889a8f4f026cb49479d8c2e07623b2cd930529128688a91172222128488945998b3214f429d8a8e8e3f30e45f98339193118ce5f38c5d0672306a2cecda3256116665db8549151114ae2c183dc8a2f007438f442b815e10a2213cfd9208a14ac5c7436b8a2e10aa0aac093043205540a88765019603244bc8d5302ca1664a66859d21ed055604981570ffa024c0aa43039226061a178c92b1e350ace9068df723d616ac8f441d98b5619348448f7882ab552c00e87a70b320864236835702aa014495480d705fe25e41ad8353255e13342c394cd2df2008401388f1092a15443ce82f082ab1e9c2cc821903b205e40aa82b30a2a1c920ecc353043253342cc83570f4e52349428469066a125c236835b0606488c3ce836b16c2248c6a185e9139e5bac2eb92870c664ef40ec85230cbe24342139571187a3112319ca9f0c65248e532825286d7417c888836b07210acea46801d092e05e40aa89230e4a029408e8dd31ada36644df82b3199526ee01c94c31e61268e79880391981035602880d4901b52d488647a781261d960ab96228ebb436459147438b621e9a181c3090606133a2ccc0930e86014c2cc85c12b52035a2ccc5990052166420182948e8708642cc8cb08e133f441c4838715c516660ab859887c316941f0467f9bce41b42d1906a8a6b2eb429a8b8e8bbf538c91b459988060d5c2cc8093259e086400e805312f202940c28165279e4b744ef94cd2df211b4184867f0b7a177a33fc35b259e059c10c89df05b64dec315d3b904a5177e0b885012a423a422ccc0932c4514be56a841a894714bc2a08ab088c319fca354375a2520e4483642439e2e45348928f93057a4332101d5b5148906ae1218af681d7055c26784cd01d610243488699279e5be40d582130aa65b2c10141ab82ae03ac20496f90d3218142ff834706b6051400e87430c5503ae0ab80eb03561d7c1ba816b26da5b2a1bac1ab02ae133c07585531c5e13341a9835708ce0514ab38309099e154c2669567035a395425192170e1214646be929f0b0e43da0d5c15701d605141098cb32caa1a6c2308ed9010e023449f40eb82ae133c29184cd068e0d4c1ab8497028a0cd406985990eba1d843b28793216a3f942af848301d60dd40d585192c4a27cc749437586ea06040bd808d0bbd0dd669889d681d7034c17c83750a322d8c075463396fa13bc996459982ae133426781450b32120c645855e8bbf42d47d5880c8b3305140698157099e148c1a3835306ae119c19a869b26c2177c2cc8be9004256f428c962513e630147ca4599868e0d5c0a293610d36)) (q (ReplayFast.packedGroup 6 0x7240ad846d1c5e034a0a8c1512dbd07262368053039229640698557085a4c720e4c46d01a607fc9e2864f0ca2155c6be879303d60724491858f265623ea11fcd33094e378a0b9c0810a6a05cc11f4923803a248a196c1d7010105569a4832c822325740aa8110829b10ec0a649fb8b0608f494449f3a15a3c3402f8f0d223644442d683b693c707343a449db8b823ec2033c20100cd273603680d2840337e44e682011b85273605a820116e6374c4e4811d139a35b4a848df90b6237146e68da90d4a26446f9817105fe1c9c6e386c3061e509a4e6c2011ba608bc1c887778a2a05fc4e6420180da053c4e4877704025aec59549c988da0d0241bd0691f260b0c8a64197832e20da388c57b0aee09d466b42e38e220b8ca2b49878e5e261a4dfc13d13774d4ca7049a586b625524cbc213003a331ca4d8ea125b90666109801d03a6075c96e80a30332011c652495592aa1c124b7c05327bd14ce2998955829e3f3c1ad8d3f061514ce109814f06b64b8ca4381892d9e522a292c525169214cc59145258a4e14924a8c439245a026ca7e477580a20c2a1bbc261005105e60bc91bf265a445a0bcd1bf02f10ca63128774840b08141bb832908d524be01e826723f924ae12e858f1e651ba635186e892531e444aa415983f6056452c8047279d248e31187450cb5188e3118c9e923356a43594913897a2462480c1b5010112be25781b90279105601a8273082923c669c80d32aa605c216ed12305b910b6216944e913f3df44dd489b8e662b1a44cc50b288120d614492a0900f05ec61a47fb8966387c3e0c7fb0279031e04c88070f82233c75a80c7070a5732416c9a52d012026387838522bd0e3e7038365101220d41c7482788de15b4214476d81363824a14940e8287050c9f0476580be0994190428b85120a2a38ad0330eda40bc21a902a8e13406421890148d734c6c38a87408bf7227c1ea4235807a547411a4599807a00dc76044e58f364d8222bcf7f171108b6116859b0101061e024818688371c14080417982f2106a194c3290255113e03685bd028a16dc3828101089e053c22785b70b7e10dc328846d0cfa16f40ab84570ac2470a22bc0d308ae0644384919f1f15115e38291bf1741113e2df830b086f11b416d43c1852a00a2075c46d01d50c6e44c81008103113c0408a8d0b3210dc53e83c108ae0c6c885445781022a342728a8b0bde1d921e0c59902ae10240c4431b867a1d92040c08108ae298430785fa81031394545843714fa1e340368a0101020c6c4888a80863701b4500843714fa08342728a8b2bde21043e580810d7220f4400859906362984a318241078209e218dc06d1402020421b8a7d09ca2a2c3c693b503c60834af788410f961ae441e88231b4e29ec2fd85e909aa1d5c18d87258482518a2fdc7050b3316641ad8a8c8b3301b4500843714fa08342728a8b066a57bc42088af0f1a020454484ef12222a14540816b07da25ec53f8901150d13963b28457086e29f4040806d14022a243c7891108ce2a0222bc43714fa275419e8a8c886f29fc2fd8a8881032a2403a84e501022a14277951f15190206227807500da16645458081258610dc26180eb104e102a21bc08128621d9c227816b12f636242cc8a8b15124cac03a81850312086c53e833508ae24a4486852317622474927408195120204546816b00ea01b450083df07da2a0427281850312086c19a8a7d06ae2984b78890d10821f2c43b94bf086e35022ccc44f01022a342cc86df14f61c9403a815729991c963c2816b00da280410d8a7d15120ce448683c3108220fc3e5882d15020fb44bd8725150d20b646e806d140252fca57844114fd16660b5807500da280496f943115020f7c6718879108613940c2818904360cd41e18a7c89cb055c2274081889e05ac0368a010102207436988f507be2a3c2728a81150e46145458ce310e2229c5fa8a88889f2a0c544806d1402083c27884eb151a2a14369891502d623d41ef8a8101c2207454785992ba6198c2278a8a903b1b4c9fa481b84561a6a39fc6a50232328235cd21f14f1115e3b7845715161ae42278a8c8d731ae40368a890e7e2a0222bca890cfa115c35c8a8100da1cfe39f8a008ed74e7c42087cb10ee4c940824457951a1ae422b8a808d731dbca2d876a88af01b450080e115122a2c3c5865f10364ab42f486890d72238443b8457086f10dc53f481b951201b4500865f2ae617a4956476b950a19c433c8a8909de1dac0368a008ed72a345458a7901be25bc5308ca914fa4a6c53d834f24c91cfe10780e10e7d1d96ad48a608e7f1e1c32f876f09de13c45428a8325c250c424183df150e3584392c52714fd1c8e4cb80288bf71c8c03685fb1b362a3a391d173151517ee500853f0f02083c2b988ad11ba18fc2fd875520821c9c33e8171288a1a145fd86f114c20d4488646a98c2e0a7a323c03f18c2503a2f9c82d1b41145e2d5881b103a2064467858111ca191c23bc5eb0d7904b69809309025a061a145c27f05161b1211ac03d04690c8601b8dac85b70b6c115c22b028a101408e8357259e37b46618d6d0b5211da115c22b05b7100c0a242bf8d1e2472115c14b080a051207bcc0d0611019603280f6829705141fb814b03fe54e458c80a108ca034c237869713420074029893d15ba16f46be86a90be6) (ReplayFast.packedGroup 6 0x233446885c50b8e497c46086c30d7a129437585ed0bd61b240018005000e1074777839706ce22f4a6d48958e5e16ac30b95cd119a21f6929881910f9220e80f903d1ffa0d944f4487d8d4a376238ac53505fe404c3f286c105f21c54265c6b3092e1bb426547158c6a1d24809872f0e2a2e522e8c051274114d617f9013132a1a9411282f910fa220c359840d0fca1cbc2d58335135e148c29a89910d863fcc69688e50772206443d84931ff24ba4b4c8e1729d213fc9e8929d24fe225422d861310463fd43f685d1297914d617f901309620bfc3f2888305f221f44ca89af0d66374c29a49af8d66404c31a87492cba1cbc4c88c5f1ff610ec7f9499585fe0be47ff49738962404a441c2f910fa125c3f282ff2026132e2658ffe90fb18c48f08cd490432b2c06848058776274a3f2c2ff20051b0617f900305fe0b143608f5f0ddb01b469246c185fe400c15d8fee8bef3cdc15d8f008bbf3b9c7968f59114a3d0a191c3231ae1173694b88211b390b4e33282d28b43163ca7c825c899726447f744138b9a40142c285a10962104c2df9011099623b44278e411b0e0f3471e8edb237210ec804900d2a2a0ffc8058013200d132e20985bf20221bbc2e690050962132a209c6ef0b9a40142588fe31c7e212446285f71fd6104c4cf8eda8b9b170480986ef1fc60fdc20290071db613862e489ca8827104c1e4810f09c1104e1e4827d01261bbc08783ff200e104c265921d2021104e2e485a511ca23b4473925d109e23146c385f108264932270c3c90bd201b47f180451c7e21443fc95a120020514808900f09c2101480244e19fc638fc42887f909c2421c7af44e19c7e011442887f92b4240040c0817b00da34cc76244cb8d7e1cbc8014491806604e43e987b7091e01fa216c06308fe01847ca82c30b5e132c2489043085a0bec8d044cb88fe01847ca82c30b5e132c809842d05f6469a265cf950d460b0c24e900f05f6421c4d785df1935124625f863688ff0fdc899447b924638921f5c08f097e0f7400c801b24510f8e2d7888310f61fe447283e30471070e1f5857b2461018e31a8063045e070c723913d086210e40e18fc100c616bc117840507ee3b4c7e480610bae0c82209c67d0995070e89e84310386449a1b4c04113ea53bc51f87f6856f134c1b441c3a2a601b403181c3056e12d440287f70fae034c0d6813c856f018c15b82c100da2b7487143e38c8a58521b4c4b50b5e046c351892308fe201443d864511ca268a0e1c1c312fa403a0e1d13d086a452a031c063227a10d421891e5213a10147a986b3092e25cc0e19047006a482c2d5872f031209ec17c917e84f704643529584838710d421891e5080a3d4c1fb91f500c21acc24b84c3241648142d5872f0d46134c0e1925d10f60f94207847a80c744f42188063224d04ce2ab85552ba9047e0d680d281e3046435289948147046caa28d1280c7018c2028f1880c744f42188439136e25f489e8431087226dc0998fe90b82018c80f82f91ce1018e1fb903700c258cc82184d30d66125c2e08227202616ac6ac8053227a047c03188d507c63fb443e88e524820f9420780a301e21b8ca7040a3a98e028a078d13d0c2a16ac112963320861a8c1de83f7206e1acc24b88d510fe16042e184d300a603c40368d590ca903c62e0822703e61f9464e86f3204609ec9af40a389c21ffc4f884e302de1d7c3b380a3014a07ac0788c788267280c2e0813307ee424a099c431087226dc50185c12142161c2d08a01213612fc1b486a5026641e21b4c075214212d40c4833500c200d430a83bd0d821bb40999079044a046493592690fa21f5c92e87ed0f3e23b42e885cd08261b0c1f2872906d104ce09984912baa35a44c48a0780da2b72360c4b50d82124426896b109f11b0625a90790d820464aa24a01a14212d45004a03886210e44db83f700a60ccc01a8a0323e647dc72e88ed1a2646ea501c05306660f7424b91451403046c01a84d3212e04fa4dbcf77244a1acc202963326ee0fdc24b8ed31faa3da47e48fdf0236134c1f187d124d1268e24e961492fb07344e6495d9622223a491c7f70082397247dc6950e09065e38981968c9716b4325451180721442478c25711e103be07796728f9b095c91c47b1877a2c1a12bc46d094d08a612e858f0452160c75282568f4708440368a028d93168c36446298c524702243c229090d1df600e8ae681e30074078475b8b4a32323a2c20115451cf60368a0e82db12cc2d6816d13451b2e1cb877d0d961d6a156c0a905590abe15582af1bc202a238dc9b70102325c50746a1881200a2323c1070f9a25f22f2c03b07a221443ec8647002204ea29ac497264e124ea8a850b0b2a04842498d570d41132e226846e894f113ca90448f84c24b3a21bc2750dee4bf2145c0510b760a2c06b442d84de0c821f7c48f0051094602393de845701843d194f280df090408e936b00d601bc61a41c9a37e4cb20bcc179012a119c23681450d2a007420586c507de1a3c2f2952b123905e60e486510c9e1e4c34a801d0456566c81484372bba1d1497a87190e3605e2115c69508da08ac328864f0f261a5400e868f080a0a4c120811d04a2132c39e87b123310946120811d0e8e167c2b1871b04a20c12116c1d7045907260e489c908da034c2ab81f703de074a0e4c46d01a6))) (q (q (ReplayFast.packedGroup 6 0x1a0c003800313221b0c476884f12263cfc7808e5b0dda3b22008c1b305f21a0c00182ff0512263c770802b0e5e0042015c003000e04640d98f450b5a1b940da88351dad00462d586c311da213c4898f3f1cb64a8476440078366001400182f9000e0a24008802b1e3e100c87f8f212542032a015c007131e00ac17c90f48057000c01a82f921fe00442d580070b760a2400283c9097a0f4c426888b0056028c0b285d9053213e40d686e30c2224dc07582e90ac245720b2cdff1c0212f401a85ab07a62134445884724ba456c03083e529e219a42bd85cf11fa0274395872911760a6427a88af02da081c2b940a380060be487f84bd006a00442d583d3108e00ac42588cf109a230492e800705121cbc04e857b014653c40b292a11f35059621f839681470ff4003402b800e0ff417c8003006a43fc00885ab053205b482884bd07a621443ec895724d2044c87980f909a20be487f8003097a00442d583d3108e49741e4872f036a02742bd869d00563e747cd930107ce113402cc0eb08dd00ae41a80068023001417c80070022263c8b2401185f243fc2d88003000a0be4003828905324a84245400785f243fc0d980050006123c31c800723063cb42d280350c62459425e8909108e214442692530fb21efc460888b0dde0a64934951326ba255c03c84fd091620241c680110afa03e4692829f21ad001e31c848f05f243fc0d98003000e01642e086b306660fdc24b80a31e4e1a0c791811b1a26134c01540a3800e1acc24b85c100b20fdc247833305f243fc31c872f000600d40b280a31c2238348b486ef00c21afc47288ed24ba1f5c3de94f3213206bc09e807909b206c40da845e81470be487f80a3000505960519178800f0be487f86390e5e123c0d9800305fe17b47959163006a12f403681651f3e10fc162800682cb458c70a90ff0e5e16ac11380511a4a435415d879d2c56029c06781ad0242214c8bc41218396029c2859515092604842ca8164819712f4397841d1d86032c00345ed85f243d417c90ff000617b431c448f891e18e617c90f2891f0be40018005036643fc24782f921fe000c31c90f8891f45fc8c18f2b006a16ac0dc829922c612bc1fb87d322da1edc24784748c731cc425d86ef0d7e4d4c257463180b2170419985a5006a132c8bd45ed8e5e59022f5c4b5006a09ea2c0c8331d2914d6162861501364b04a1496da84ab169425a82548a2f3cb479d8f050d4a1cfc36187ab2485027e15d8365013e1aa2265c6ef22d504e63ec8138891745840da8fa0872f0b141cb447782363a6220ecec3058a3cb21dcc5ab0b6246d21cbc72f0b56269a1b3d1bb0dde46f20ecc1c70331001e003857d03b10a1e08c803b036a381c405814084ab1bbc4df4223a23a43cc4c5911083770e745b18dcc836706040bd806d000a34fc14392cf0566012c00182f905fe089c0dd81b3021e29649088fa70fc64cc40438113005d06ee0c0817b06b60d4c03681bb050e012c06b8585259e34fc002800305f20bfc0438223021e2bc45d081b31c6617bc52c8b9f127e322c923422386b601b407592af099a06cc7198a5922fa1464289944c83770a1c967800305f244748798cb7222106ce66c8dd2813b1d0c6c3407b836a3732032c06100f5000e001800580da0b6a001c00305fe4042001c2ff20261f943978223000a000c25880078b561b0c9ad890a80070bfc0018f5e800b088c003800305fe404c3f2872f05f201947b18f61000a3d741fb840500ee1acc7b28eb9089a100c24b806103663da2032c00705fe404c3f286c105f2027420281bb20620d1c41d901511c601920ddc2ff0c6a1f94809872f00060274202836705f2405411180070eb62394929887b1c0e3fcc31880b11af6510481693272035027617f8edb013a06ec12a436783ae1d245f1922f099e2b5a12ac0070fca1b0417f901305f20194a2096c725dd019639780651fe611041c78991205e06b424b933f0a16156a0ddc2250446000c17f90130fca1cbc2d5863500b2170400283f70d66100c24b86c311ca239c460887b118a09547fa8ffd0776235437785c90be216047fc86390666075c3a481bb1ff5095617f90130b56088c3f2872f0d66125c36188e510f6170402c800705f2089c058944123ae238c27f8e1720161224245825526190276111800705fe404c3f282f9013a405439785ab07ee1acc80b8403092e0eec030901f03661724226930300ee3fc2111c2ff20260be43528ffe800f000c17f90130fca1cbc36085ab0c6a0be40038d17044615f4352864d1ec2406480a88d3007e213ca30422385fe18d400180071a2e404c3f2872f0d8216ac11186c311da23a442788cf0c9a18547b3890b2055088e17f8007200a0bfc4b94065a02a22547f9400780060bfc80987e50e5e1b044ca86a5000e185480985ab0d66125c36188e9119e193421c8f5e800f0bfc8044005a3b62642001c2ff20261f9417c84cb106a14d417f90130fca1b0417c800300c61c2437686a50e5e16ac002902b1fe643941b2887d0446233447284770c910016218900880071c54291853505fe404c3f2872f0d8216ac17c86ed1106000cae68895119a234c69d901524a6497c4278d8f1dba4064479954d01262b2c165844d28ea019440340039a5e3fc47fb8ff307721a94112872f0b56185470485172466) (ReplayFast.packedGroup 6 0x272051c2971ba60e6c10080a30eee189c6b68cf7069202643fb87c3281e06b40dd40a385fa080408e839d073e373467b8dc500060ae404fc3651b8e0c3c5ae409d816a01ee0e7808100f634ca04bd4ed0add01fe25e89c680f3080471b405d8652119ca8c40358f1a3f4a003ce890275000e03f898f000a000404b91288003017403c8003000e000401a84bd0b6238d204bc003000e000403c85ab00ba1cbc2f5407f8006000403c80072a8e017403c807f0e5e001c3528003013a449c001800700f201fc2d586b3092e000401a805d0e5e09ea03fc079000600040039547000a454203cc07900fe263c895407f80f201fc8958003000e046400080350d66125c09f805d07ee025c3769153226e1f4c3db87d110324974929909908ea434c15d83650c2e027c051409787ee000c0038119000200d43598497027e1f4492e805d044a001417f8f99012e454c89b83bb00c242643cf844d013601dc8a040a3853615741724097823200d43598497027e1f4492e8225036a0a1c24890e721da0eec03096d10f3e43a405c96330e9243ac0eb889a80ff00148aa407980ba000c0008035000e046400282ff079201e498b9331079e04fc2bb857505661f4492e881905d60d94877883505a201dca8d844d20ae47e203cc5ad0006001c08c84b32661017688e8003000e028c65b814123660ff403c840d00ba000c0038001012e028c00283b9019632dc01a8119044a0bfc8d583bb00c2409439f8d950e5a026495c91b1032e436c44c80ce80f3000c0038001012e028c65b805d006a046411282ff235a0ef404d8079235601848128d9480f3028c00180070002025c00283b9019632dc8d6811900ba00d411283bd013604e44338ea30d4a18543f5866911de050471d82ff07be409436194e126de365439486e70d96017c2e9405d8006001c00080a3196e03c404b8079017e028c0018007000232dc01a81190512017493440798146000c17c822280bb49ac3e9830d0f6e01fc03c824500ba5a0486040cf88ee46ba065c0a3000a0be417f8e568147000c0008007000a100c0519547239d028e20180ca812f000400380050006025c05195470806473a051c005012e46d40038cb70005025e07d84030512028c0d685ab000e000c000803502320bfc0b681af07fa20645c6830d080616ec01a8119044a05940678096835f04643719025137604fa067c035019e1eec812953482db1f44812813e82cb32dc7d6409780a2025a067c0f908da3b7c73b8078812f033c9b58097014e5a043d88e770f3d050600080072a8e000a07dc0fb01971acc24b85ab000e000c000803501961cb413d40cb87ee1acc24b95472392032c08c91bb24d2553c46a40fb800e000c65b8003000e0004078d5472365032eb1991c48147028c14b8617019616ac00386a50006000401a8119044a0bfc0b282890b76100c1fe9025235603c49b7814107760c343e887ed100a170c86086110d2203ea0b2c5ab0006000401a80070232059435983f7092e1cfc0a0872d0fa21f5c47694e110f654cc5ce83672c6623548e241658196001c0018255236503c63719025137d032e2d582990005028e00180a30b56000c0008035000e0464065873f02821cb43e887d710f623b4078953302ca1bb487090e32c660fe486f88d521b905967da8fb72c660fe47d988d51f5d03c67d686ed21b5032e25a8002814716ac14c4001800e06cc002800300023d6479d86a50146032c78283651d2a207c40c8881109e23944898f430d6658cc24b8f4f11aa544c7a383f91ead032e00281b300023cec00182f905fe05942ef86b301e2125c0658f5682cb06b40da8c571da903c60518007000a06cc0008f590d4a3cec00196330dda3d3c76a8e1326a6544a065c0a3000a06cc0008f3b0006001c08c82f905fe20d476a803b036a05042ef87d12c660fe443d8f4f11aa3d1a051c0050366000479d8f59000e000c17c82ff1eaa12ec0dc87310bbe028c3768ed502ca16942018f56814700140d98f5900060be428b85a5131e3d5a000c1b300023c32015c4392459004607585608003001c0d9800500060bfc00880cb0d4a16ac397809d0056000476481b5058a05941c784bb1e023d0444c845d0a6a3cf2000c72f0b561a943599633092e1d2476381d713221b0c0b2873f158e239475f8ed1000210d492e8ecd08060fdc03b8ed32aa23b2a015c0030196001c352872f013a00440d9802b035a06e462b80a30d6658cc24b89911e05027602184bd0139028e62b8f010bee03c42e88f3c8057032c39780070366000c452802b0dda3c042fb83650b0100ae0d9800505f21acc376849705e100460d982f90d06001c001801100561acc24b80a3019616ac4c886c311ca21ec0b2816d0dda3bfa0b6c007002200ac359849703663b3c46a83f71d95059601d81b50e7d032e0d98f1c8147004401586b3092e06cc17c86830006001c08c872f1ea2032c175881f1102028a065c72f0d66125c0018007023206cc1b283851e0e1bb476b803b02821f4443d80a391aa0fdc7a4402b83660be43418003000e046400282ff05663b84015872f1e8a010c1e986e5108e0e1474e402b83660bfc77082f90d06000c003811900563d147a8804307a61b94423884b103221ec46782eb1c2e0d941c084ff1e0e3824a208f4c805706cc17f8ee105f2)) (q (ReplayFast.packedGroup 6 0x7268c3907d138246220ddd34305de59e40dd81c9050a34fc0348169069e0074891830b24ca054c0be813f180507261a7870482172a7c08541bb86b20d3c01441b98daa1c020dac20d0cc603843b583c28367053c417410b81022dd408541b1adb22c0a0d7c5850b7616dc5868e0a832f00041f741838ce615c430285ff1a061df20b6c001159651d20b2c3d900b50506227865a827f00040548aa8827700041098a56823b3f1c0c4401f82d2007a08cc54313b903ee55b8c20819f382c2cd832c80df1d0438c86b880af015c89e806322a2033c8939603085e00048a5809700de098406981cb038e051422896cf02b2277c11440cf80ae018c8a8840508a202c600084050295015e83580b1224e033c8a8840500ae03ec5fe844112de3e5207dc3f722660fac8a282b722a5015e83580b1224e101478c8037019e45441fb9133201e1f9c02b914b07d61ce48a2842d093a43ec1f188d480af02c48938057019e454422093df1f29033e00080b1224e101407d40b1819e454408c82511f2a454c21e914b023a02c4807411d800218940bb817d13d60472058d06b008a12f409d80b1056a594209dc625292a35ec27f84772289046600080cf22a203ee0a58450819f1c8404b8261087e10ec7ca914b00de029c39c84c5201e142c8289144812f000406580972c9a03140b69151019e10148c7843f1d262b2c07d40cf823203140b6809720d657fc09d80cf231e12cc67040fb812e032c09d80c520d604640368bf72c1e1fec0d681b528ea3a4a062c1190276025c065964d00da01d40a08e9302ca033c8c7861905b600ec1e9884b119e213444588510f8a211c929813f0132486c8ec80fb087e0a746c880c501be17bc4ac84fc82cb04ec04b80cb096610148c741418002032c023806d012e2084b26413fa14a099c82941198002025c0658119008e593403687e301a1046604b813b028212d4749811920d62fdc0da87c108e5046609d80971d2600ec0a084b50dde16940b6813f23b2060c0b2905b29c20464a824183812e593406583471d2604ec0c0817f0d622fdc7058f2f120105b604b80052c99059613382c311d5050604b906f23f6454a09fc13b012e3a4c01d867f027e05048a991451c8e23fa0a0c2672176132c859413fa0d641bc26590668277032c04b964d02fe408480740978006025a09cc139201d049e7c581b52221025e04b812727160b72093c09728c601b409381ed0f4211ba093c0cb0096025c093809105ad049e24280cb0096025c0438127075e00741819305054224fc0e44127800200740bb817d028e3f1c05482d6812f098496782610196025c17e8003075e121402580d70b0e1c148df8127265a084c04889d8824f00041308003024e032c02592ff01ae025c17e813b19e6043c8df8705075e161c03682f305da558403d84cf099a12540b586548277043c8df870504c20ebc242806d105e4cb41b182ed02760a5c09f8e291c9604e41358c87152d04fe2b78b59170628bca008bb8827748442b78802812f09840658003075e121402580d70b0a4bfc0368165068205dc0be814f0e0a46fc04b932d24224cd4693412784c204ec9b980cb299601b41ff9431000659d49e6965519e60d048b98165021e46fc03d8127099a0de4287918c82770984001813b027e05040b2c81719d905061959173237e1c140ab807a827f000c8b9813f237e1c140a085850b7e59540a78e7f265a12120a0c26124ed04fe40b91d082770bf408782610196012c06b80cb04c2000c38291bf010e45cc025801d0b0e16fcb2a94cb279a0ffc03d9431099e1334093950d2ace00bc87b8e7b0aa2121428c91808273104c809411d8a265462078c213127d033e20280cba6f6033c07880ca81f710f40db85e481e309d413490b6819f4dec77b8f1904d6032e0019630814754a43ff9348813f0c240018304813b113c32b409780020ab2041c085030501fe0c88457010101ee3d28b3517e25b5c5ec40798b5e3bc2000c0791b8e000c6fc8d6d00f634cc2d984b500fe37b400089f51246378ca878dc5023253ba000c001080e145203fcd6d00f634cc020811d04ce08dc3fa89231182378ca99950f1b8901ee6fc8d6d040201ec6f68cf7007a12ac08e407b8806000203cc00100f237b4203833505a901e62f480791b8a01ec699950f1bc6047413585cb1bf21bc435184a903f101ee19a811d04820e7c1cd820105fa0a3c2fe809680f304741248df8800304746e9807b0002371c03c8b7319ee37141008d3300fe37e203ccdf900f2374c01f80011b8e01ec2d3811d049226646e288c92a1e0bf4427823f07a501e66e9803f016a01ec08e80011b8e09ac6b685fd1c721fc44628e208003374c0008df900f217f467b8d6d00f60474377892e80f302d403c407b9b9a01ec0418ded013a07f40f78cf7040238dc00180ca813b374c2198cd11bb9020e1ce83a1010602d410094f516e638dc715811d073a0e7c0018da9013e3712041c07b211a374a03dc09d1ba604741ce81ef03ee0e7c1d08dcd1b52383c6ee93f92a120aac1548df319ee184c2ca80270b5a0b1417b8dc501460c3c6e3807b058a0e741cd82ff0eee35b411a808307162daa051c2c5073a0e7c1cd8b5d16be0df41bf876c813b028c04e8ded000607f40f780cb9a7e060a04ec0a3052e07bc0fb8e370c4e) (q (ReplayFast.packedGroup 6 0x4e0c0f784091d623a6c0e78e8b024225120c7c08f1bf634240c78cef008612f40f78d1d0646102465c4323897a0c6e2b485652afa39020e7c31b10be51620c7c08f031e34540478d051bf61294b54887b11ca023c04d8d1f0b5634020c7c08f0982073c0c78d10839f023c68284c10ace159428588990c6e33d41b88cfd06ca303a0c7c08f0136347c2b2843103be316204ec56b0ad2027442c818f066639e20c7c5690aca1bbca8b84f32d4639ba04ec5690aca21fc44596a909e61bbc74d408f813a026c6fd808f1cc20fdc20184051cfa3ac467495170b4a1bbc92e88c31d52098413992cf1b19023e04e8dfb0ad615a40e783231baa100c2028e7919ca01841f2885910ae21fc44588631d463a2c195818f092e127425696c11d36023c753418f88065aa474d83eb031e1104753432b8ad21594b6184f486470fdc1fe8e5e839f02740e783f71ba9073e6fd809d0dde15ac2b48565039e393c19184f3110e497c43d8ea32d5239a473783eb031e110473943239bf6159424e84ad1cde39cc1f596331cd235fc21c82c3171d073e37785690aca545c42c888b09f503361618daa813b37ec01f83291bf612c4066809d007e026c6fd8d87108e49740c7843f1d6239f4204819519d1063e2b48565039e11a4233818f18c6120c62c41cf8ad6159c2b48c4b189a120c62440cd813a37ec2d88419007e026c2b5856707fa077c6c381cf109a3ac474588a1087e5a9422d80cd1d4d077e2588dfa839f37ec01f81ee819b142c626409d9bf600fc9c1809b1d3e0c8c423925d013a39bc1fe83291d350276a8b81951d36102466d409b839e33e404d8625013a15ac2b2846d03be119c62780c114a5026e6fd809b019a16c420c8dde865312c40f7409b8b7a073c6fd856b0aca0fdc201809b06561894194869708ce37bc00e86ff0941026e20183f70b7a15ac2b385690aca0cb46868e7901361bbc1a484f3110e222492f88e70c3e107c6dc857d2a4a1c9c1f04349892e12d49a88d4a865b10142b58569065a545c199c3e500c23392196c85910ae497444588631186187c6f785c90b4a16f42b485650dde13cc2f88497096a19f49a895211a5d0cae2b485651d1639a4377951710b2222c2798497096a4d446a740cd8ad615a422780cd08120ff46668e4f00c20f9442b88630d2a548493d8db30c3e394a066c1cf1a1237ec72f86ef0aca03340a28705176a29740608c6c819b15ac2b2846d08d205c458280cd1901095e347956e83df15a42b281ee83ff361c91a951683df27bc6c341e59146153a0e7c06d039e05c4069818f278a15540ff93df04a249ec6f48dd5009e01446628def2c6e07ba0e7c46d03ca034c6e7941908ce073a0f7c99f1add073e2b585670aca339c5cb8c7f278a55840e741e59bf6079412b80a516325b3c34a87cd1a4a37546628d6f1bde013c69a84bd133d079669c825701a623c40b8818f06de07ba0efc56b0aca119c5cb418f8eb2159c0ef81e50ea215946338bad14b6063c65143238b5a3a320cac56b0ad2065218dc431082d0c3e204809686130234043892713f90c1639684ad0cf50c0e83f843f210501360a7804c81e31f54246404d8606013404380f086074b746634017802e008455342f98082597c11c4267841a598a0cdccc70336265a042c01d0116021409d421586ae56620dac16b26da4a420c3c16b042604ec0c39290832f2f545aa821517ae06d40368a330626099c5ed8bc70c860be465f85e90812183c303893b272a065c291958685f3099c5ed81b50ece1dbc17c84090c1e065a17cc1b50ece1e440dd88b315fe3e1404b4267842a2f5c0368a33041e06d45aa8dbf152614cc5e083830e1e4f245e3421597aa01b45198467178e2f3c0709173178a1e3c5aa81b500da28cc9f8897506f62a4c2998bc0836b08540da8bc4842b2f540368a33041a08545ec927310821f2c5e3890d0a82149c2778a9317a62f440cf826701b20f145aa42eb829e5b7a10acbc717b22f540da8bc5067a0ce457f8bbf012a2744549854112ca2d520dad17317b20bac5e28b55036a0cf419c8aff177e02544e88bd515260e1c17c41b5978e2f5c1758bc500da28cc1e1883f11ba210443787cb16aa08345ec95f70182190c0da82150cc204143428bfb01ba036c004807d0f6a1efc92f88511212112c223841f0a4e2f5217cc3b3178d0bae5ea8bd705f2366c5ed95af17b22bfc2f7806d14660bac9ca42f984362f6404a835d252213bc5e8421580da28cc10a8b5485e717a406242f183fa1c6413d42ef8c821a1a175c63f178d0b968a88f1b2022451c836841522a908260408209040e288a16bd23b006e35ca000c00115950b560008322855f0004157412180020482168c001157d0afe0008f32840b000410242b9800224aa15ac00113d502a600080a882b300040ac42ad800220b2155c001104d0aa600082be829700040a542a18002195214fc001093504ae000812a8537000461a4289800211f2143c0011a410a16000862c84f70004212426b80022472134c0011ae1099e0008b7084ab00044e240e78002039a124c0010ef109160008770847f00043b1423780021d1a11ac0010e2d089e0008cb4844b0004414422380021aba100c0010ad900c6000803083fb000423541f9800234da0fbc405005107be2aa831a839f1b64604837b1859) (ReplayFast.packedGroup 6 0x131c11b8ca6864f1e2413340cb88da0c9a053c46d01a60cb41ff83fd07ee119c4e480a7066611b44d08145068e0d5cb6496cb0f6601c4ae480cb13ae163458682528667000c053c9c908ce0fdc1fe83ff08da007436286f526964d241998019014202940539391014654a426f905905420f0426795d513f6147a199c3ff07fa11b406894ab00510cb60b083fd1ccd0cae8b887408653113c4a5413f82fa04fa193c04d01a50c8e01b9606863f283452795db14bd0c6e91c93b886330924af9868a8627100c1e042e58ac64a22122c65d20d90216042940880470c9c2f1825d00460912160c01d12350abe1658313123d0ab67f190110582400a111c36516dd08069dc8b9a8337053c0cd41efa61e4c7461d8084811f023c23041e7811e079a0f2c08f0f59077e04788b8818b03146f89060818b0114020900480f7053c062404d829e01ecb6f804c83a734fc0c441d1842607446a881f5010a4c8a099c4a7271d04ae0a7830a81ef4e3c24040c59aa2084c0c281d103ea021203dc357009901ae41d8dda809b013403581b2809b053c03682db013e01ac0eb81330aae148c001833526e2382c931804d264d01ae036806b00f6006c0238053009e014404f830b268e03dc0a2874918ea071c0e58133018a0ab44e796eb1df6351c3ef40c580da4dc499385231d02595c19a872705ca4b845cd93b91a0e37ac237864300c62b4c0628b3281ef01ac03d801b009e027c9a380510616014c03681451c5901ee035806d00f604ac04f80f70aae072c0e986db0f2601b49528e811f9a322c1118201055e3bea0e9c12b013e03dc2ab807b00060cd4035806d26e2074c291809f24724ee477d88550a5a498a07bc12b013e01ec001806b00da1d2407b81d38f9a140477d40f78f2635f407b412b80f601b40f7407b829e01ac0369371013e0c2c9b987492cae4a9469281c7039604cc359942d03a604ac43082bf0f261e4413489cf264e46fc03d41d386164dcc3a4806d03f60a82035c06d003a077c0fa81ed03f607941a3806b0542074a035c0a1039a249c18c806b1271079602389d083bf07940ef804f0ee9077e00e81df03ff05a409d41e580da07940f7c6fb13c50796036809f063e0a6c16d874883bf01b44d041cf80060a4a0cac5c92161063e0368a2a82c311b434a82db0e09048610d94cc80cf01b4033400180023f0a08fcb6d171d04362338170813b0304040409b8b4e0f4a047cdfb011e047c04e809b19de04343598403080a33c468e8cb924761fdc44684b52a790436047809d023e37ec24b83f71a1a5a840b08d1d080e32e204dc09d011e026c68a811f0806047c6fd83f7080a063a04dc11f0986023c04e810d19e2026c2028cb8821b1acc08f409b811e027408f84031a3a09cc047809d023e100c68e8dfb0136347c2d583f70dde343475492550329027608f8dfb0806070c04e8497080a1acc1fb96b32d861bbc25a8d2909c2352a04ec11f080637ec04e84050d660fdc0868ce52d42334a086c1611cf235fca9e96b52475027608f809d097e073c086811f07ee37eca9e888911ce223c3fc923b0dde222c46396a1013639cc73e8d7f1826000c3888e26821b37ec08f809d097e073cb5086ef0242026c6fd85670aca334c7398e7d021a1cb41948e69128a1afc0d681e511d9073e08f840307ee39e40b0840519c905862b4856502c2065204ec1cf00ea047c2018dfb07ee02720e7c11f039e101466d41cf823e37ecb54887b11ca10146fd86a30386047c2018ce52a2632ea0e1c06d0681063e238849d013904861fb811f9bf6048408f96b903be047e0f7818f0242026c6fd811f00720cac0e181cf06360c8c747842f03fd0c8e02793de839f048408f81ef00720cac0c781c3009e026c75581cf27be3a1a0ffcdfb0b620f5442688a10136159c2b2831b0a9a1cc472441c38242047c0f780391bf60c8c04d8dfb1aaa0c6c6af411f831e0484047809b1bf6159c2b28d091cc2396439681c3113a047a0e1c08f1a1237ec04d8e6102423964396818f0ace15940e1811f823e153a0e1c08f1a12063c45188ed068237ec92e809b1cc2048472c83291ca607bc2b585651a8a070c727845b099e31da0e1c56b0ad201840e141ef831e0484047809b1bf607bc6848e611cb233340ff832904a2394a194c4352d3907fe0f78121066507be6fd84b1065a063c09081ef19be07fc1a08d5483ff04846fd804307fe39cc0ff84091d4d07be04d8dfb03de010c18d8ce9069237ec021832883df063c196809b03de0d046af434988123ac20f7cdfb0b6210ec0f7432d9bf616c4090808f0136347c68c843b096e07beb5288a1109a0f320c7c18f065a023c0498cb8831f063c09081ef1a8a0d2404d8e611bf6048472c872d0b560d3c47688ef111a1fe41b1835d1c450d8e2b485650de613da1aec09b1cc237ec00192591af10d3e36186bf0d4a1bcc7024349824207bc199d6b91bf507be0f78332863716c418d41ef9bf612c401c8dfb1c8207bc423884d24ba22840ca83491ce60ff4753434988765a92199c09b1be90cb60868cc4865737ec2d8808f0136347c68c831b887617ecb52418f826a04842b585652cba133c2348c76824337546fd8121198a12c418d4121831e0434abd81211bf612c41ff8d4b2d4210246ad41219bf612c40c7810d003a011c04d81350086))))) (q (q (q (ReplayFast.packedGroup 6 0x11b4069846d00a20344050801d134224f40f7828b04921a6c001821303fe163c2c3894f2bca4a7a0ffc05108da00744d080d1014207fc14582492caa48e4a438d7d06820bdc04f4249809a0cb4028846d003a1a5c9b9863b0fd227844d080d1049224f40508213044a07fc37041ef83de246496741ef88da2674339958b0682000c04f82a1057e07bc94f42bf98764c740018769290e19cc2c3823d042624b498742a188da0d0404f87690ce6562c4ce948700a20a840e581fb05aa161c0b482be85ab11b4028899d0682027c9ef804d0cda19bc3b482c12a6e0de492b416d881e064c0b696f70a121d3c44b887508a505b63a687552a9234f2088c749022226045ca40238ebe008a042c3570109059e3c2854a8107059c0414093812605b20f9c1f305a9056603681588477000c11d42bb808a0c8a115c00306d907b61dd822a83ab12c40ea40c78576031a047c681011d05660f6815886d70a141b543e5a72e3e1a061c09d145e030c50543e386222e4a1c6cb4715f60f8c1f28d23169e29d41c68b4b08da28741f7c98328e607843ee88a8871b0f945a783e314ea2bec1c692bb164d0f9e38c85510f290f961f18a75164e2bec2a089651b362c5a1f1d491162e2bec0268b4f071225fc59343d98f02579a177c38d0416150c32082ef0eaa457a11ac2132cd208d216fc3d905be0f5a1ecc60d07af10140c4840513b60c4c8df829508a22c9a1eac93308dd0c4e201870485d30abcb0b414b965e0ba2058c403080a0c4c23680b1029600a2058c313080a02c448c8e1c81630c4c236840301610f3e5248a4c879b024c069423b8476012c01443c78ffa3d121d5c3ab276e30020d2c1a51b4a3bcc0198f70878b0ad47e343bd8ce619bc33890bf2b790ee62028f0a858f183416343b38f121e145c043a180263e320f3c0d903cd0e7e0018e0a87370e6c72040c98ede0324232439d8902548a1cdc8510f7e144204ec0bf01390e5e3d1859715650e3e2669567013d0e16053840a8707011464840418086010498f438182d614721bdc7910d690b96172809686671494590833316850d5659b8b490a8a2cc2189c06d0626100c001841a86772faca5e8c7a862700142028312820301b408082db065e1c1219cc3c71a4d0cbe204872281474d2426e80a284d72994742407380e60cec13542df880e00a2003c7c30fae06dc220800685af03ac5cd42c78f2e4d84339846d0f2e206c47d42a7841e191a083c0df020e4e4ca0f426d8716243a07fc0bd058e03fc408426b943a291419b8a38801b53bc3fb800d1335096613982d683e30984305859326c2096404b41a5807e00e40228eba82df042c0d2956b0b3e0a9ca054155a0b20fd42f0815482c72b040b78abd09de058a0b7c16f06f6086c1a9929082c7058c1ad8ac482c72b140b18ca91555058e562826b15862b041c18abd02c656a42758aba82c72b041358ac3158a299c19c8aab07062af40b181f115321b3419b88b1107a20e44119297297a49c416f41f1958a09ac5618ac106722aac1c18abd00da28140b4832f16c636f4275852315761c144c981571fad058e562826b15860ce45558383157a299c0368ab902c60d5454c416384d62b0c55c86631582281410781630d9a0cdc45884d503e220f413693f286ab05a456286d504d62b0c3318ac115560e0c55e839300da28143c593f5065e2b1c55087370e1e210441c887703be135c671433999522b12135c26b25ea09ac1aa8ac485bf1c94548426b84d6119c55c426b88da28145608aab158a05bc3058abd04d601d42758993157509ae56280e1158242a443641f1940a2b0c3c68911157105be55582df155605bc5629185070905be555806d140a05ac560816f066a0cf419c8a671532514436f92032bae3b941208a9115722d8c06f866a82df1e24371806d140a08341d6884110ee05bc1ef83ed071e2ae46718ac282df1e240368a05041a0eb441f88dd108222bc560933d003a05aca18876f09e22aec0b7897b04d62b0c9ba852303e20dfc2f4840b07ae0f649998acf142d0dfe3428635266509ae0ab826a86f7021c04a837b07fe04921afc21b06be10043cc437b812a0c3c53342df812a299c16f8335067a2b1445b838485bf01b45028087012a01d40b5837b157223d4a2d83ed15822b143b7812500da2814106837b15720dfc1d688410f9605ac1c0884509e203645488abb08ca0b7c4bd944084d72b040b58189030a4b7419a821b1556243413596fb157509ae555833504d61dbcad5838f286109ae99e816b126a148c28e826b03e10e3e562878900da281410683ad108221dc4578ac107be0fb455c80e106f611646a0890700ea13c432f840d0a462aec0ab92dd071e146c0f8438f80ea062499e893504d709ac3c980eb07ae290a1c2cac3070705ac0368a05122a0f7c560838311ea2ae21c1c20d0f1a03843318ce325164a3c6b088790bd2210c1e19667066a1ccc81f8ac687034ed41bfc78f15810dee10680e112224b64439874f0f8e2b14438942b12290dbe8948865224107a60f4866686db34fc014436998aa13b463284eb18d90d9e10d8169117d0d962d2827306d10d8e377804113ea504c3fa857b1182544a1aec8a7115a20ac32c836d03c2041a1a7c229012d0a1e24b8287264d0d263148518866714fc59f432d8c1605860b08e66846f) (ReplayFast.packedGroup 6 0x4261ca814d06dd039e0738b33168a07640848a73168a084c0a780e7166613ac6428b3a83b313c41c6410982122cec0738b3309d62d12084c109169a2d140738b3309e220741c64109968a01b450d81d915f1039e5a28109071a039c2778b3b0436459c1a980e783c6039c5a68b150716243c5a241e381ce2d345a28121042a2c5474b81e2842b0d4c9768a7283c725fc5924109968a039c5a6878100da286c1078121164a0f2c02e80c107b207644548a73101e235c08482c928e21cec14b8b412ac22c2a0ecc54307dd0426b3e8e9681cf042407381d88213155c5a281d9195229cc2918109162907665a2804d14e6366c58a81d90a4604220eccd9b162a0e345a292af164a100c02e964b121904264b28af8815b2c7419e8c5c810b1e9404a87a5161202145f783351c3a2c240368a3703b21e94584808517de01440568c370c1a4e5a056cb09010a2fbc0368a37066a078c02880ad02122a6a0f1cb09010a2fbc3d283351c3902160368a370f4a0cd4042819d05d62a6a0ecc0c10c6506763c6820d017a36c41c3930b12ea210403a81e10fc2577c0de408580da28dc58f8c371612021454d86330c86150437b9394810b2c7c0428197009a19940ce871e810b013438f8085163e0676584864100da28dc6df89b5155a060e29182b0810b2c2438f8c3700da28dc3d28663185203d458f8dbf155a02140b584ef185d0566201846d0306034c001869502b224dc07585610221060e001869502b2060c1ad816b08060b5a0c1c9610426066c11f819b08da3ada0acce0b277205643ef8cd508da007434c80d3033a060a0acd3b91c1619b431781d902b21834236869903fa268419241d9a772382c23682fb01a6016c91c41599c164ee4052846d02b2162c06941598f420564705419f837600a4043819f27160b648918228833f00a40dd883b24ca0b620c5d1a50e0a0e320b6cf73021504860b68b9f02422e9c2758bb282db2ecc4ea8bb92ada04865d9818b02422e7c0b68081033e4fd4a10419f8a7a062c36f86d316ce2ee4b008d9b170105b6026818a8243062c026819f031601b4516808103c615445d78b9103b2064c0b686d30a4256b469e8135115a19645f680750312048419a890d170105b6040806d145a062c0f18b910aa22ebc0cf820f02d6139c1ef816d28b62e620f1c081033e01b451680d303b23e4a0cfc18b009a078a0c5cbbb0316148c2a1853b0a5202045cf819f175d062e10a8257173e08c40c54257a84208541af818b9702062ca25423184360d4c8b3421585aa0cd448683531701078eacf808083b3027405e8b9082974114853814a82eb32bc1f14133867a17bc46d83ad0eae1be2073c01d12d5017602e804d06aa01740d4833280bb13a40ba80e700ba148c508806d143202fc75680d30266034c38c894d03b21c6492741d98c9e19443c982570d2a07f4367838d05b60f92099caf71626286405f8b450c861e34a6997011f2e2cb40998b0082eb039c02e8a110a8e0f9c59840e794e201762918a6f0a8214e4073805d090629b202ec0e700ba4ccc9f58a6c80bb54c49a6805d098d039e49287190f2236dc0739531098e27dcb5b85bd0d9e119c18c40e78e3236dc03686350f2227fc492848901ce1b44195871b14e650e40ba8a6914c603d4194411b8b0e16542c793e5090d040e081808115ee082c291811b15d61e3ca25890d06fa15cc135833515d222a42a891e310d62bb42b78791125201b431a88df0e36112420696c48237040c57b81d90aa22bc4278811a83b3020457b8afd28e622b432c87812926283c576871b28fa2fb40f080752b5a04d41a9818882071cf42ad80f901022bdc38d81030f1e1e1c575811b99520e32081caf715da2bd40c9820b1286251c29181bf0ae622ac45388ad110a224432c8105020652fc0f180dd01be036c0048aef15ca0764206885b07be148c08d85070ea6136c1f68af28237250c4a3811b2a5907661058573115221ac4538891032606fc24b8505088a112408d85ad097104360868b13012a043410a8b12821b09845bf89a51882053c0d681d908ce308461f8643009a043418d90110456100c836912904620a620ecc19b029e0764174431b98862dfc61f81710bde19048a842e996fe066c036846f029e084c00b826100da01440ac89df05d200a402d82db06350ba613096cf08120d3a16ac14f042626e215fc14f02590ac60a78198850f386c0c6423babae11ba110d209078d08060138dc8830b38740144165868e01b40cc8855013e35f477d89890ab104b6096830a828b025c8df838c825b016c109801712d206b400e80032dbe06246f28187259e035c11592ff2676161c382812d050e4bb402682b30f4a40045cd89b1027a0ac48cb91912326465485e87d10c7a0efc35182212479016e04692dd292e0234b658189042606141ab823b2a3e4f3c00c801712d20514a45816500b60f6c15f820103e609742d082e90b1a1ada100d3cf1aee080215fc0050311080690d8b9a828b02340c496cb04260d5c11d951f279e006400b896900da014c0a29285057e01342ac82d51aee080216ad5611dc65b1215fc08d2d96014c2a9838e802f007400b42a194b6297c52981db8712076a134c269012d067e0cf83808517025c22142498422083c52241ff8ce626ca0f7c2c5120103463c790c680a3)) (q (ReplayFast.packedGroup 6 0xc2e03689f8832301b40c842f7803a49ba178c01d13f90b9600e8978858300743bf42a980da165a0eec01d03b90a8600e8940853f01b450a428f80da28a213ec06d146109560368a2284a701b4517425180da28ea11bc06d143d08b60368a26845301b4529420580da292a101c06d149907e60368a3483b301b450441cd80da29020e5c06d08dd06de0368a3c836701b451241a380da297a0bcc06d14b505c68df870503b1050635896aa80173c342f485a3087e05041db800b007e39ac42488c52202326c3888ad9227615e42e381710c82261488e41719b9639ac426888b118221443e2803f087e503c736911d09620c4c609808f028b229c4bb41419e1a09d4880413f8f26119c178412d805e5954172412b82d200b4a044129805e532a069c1ef036e512a059d3270109028e036896e80e716d414c4069805e3602016c02d21e201a400e8409012a01cc04b82528123083ca2192d8805b00740168073829e021c0bc402d812a084c0a790f1005a06b42368075057e06644b484970a46155c2a98467014602440398b030632118a048d00112ba0242051c10d227203443e482028123243427e95c301220a84488820d1906240c63f4091879e244462740698426053c051948b00d202542d08091025a25a417b933b093d028e109814f00d20254b678de512d208a2012c4c9004a01ea050c049027d022e5bf8a2b12222e5a033c02f02e101567c39103007e0a3a017c467005d011630c8c950bea2324465884f0ff20f4c71c9060805f04ac017921d04fa1a5400295e4805f113c34b868f025611b4002804504aa1d9c01796cf01a63adc0e581c7014208140e6402f808a1a3c227869704aa04ac34a801d000a00bc3279029028a025436e402f8256019c347844f0d2e09543b381410fd218eca92862500aa0074002808d010e24c42b08c170abe25ec01781a30e3a37940594067800a06ca022c12b055211b40468087008a01dc1289519056a08b2022d173089e101434b868f0d2a015400e80450e4e193c814804d01964154a0680670dba07e437e8719046e0a7c5b1808a80cf032c026868f00aa11b400e8005012e179c38d8b031f0d011622784050d1e1a5402a801d0cfa18ec28f80a3012e0ccc892914b20d241d40228129201a019ca0640a38c76549400280a327950aa604a812a830f470c03d412b81621a5402a840a825344c459c91248147448c430405588ce015434a800526920ffc5104055803a0fc415483ed000a11b4051812b01a615840a5805506161fa4236800526a24bd40c38c2b021604a424c807706e1061e1b9807f1f6904a6615810b0c3a126202ac14b0ac211b406987e9003a16fc359865b0c4a061cb2e849900aa04a20c3c46d000a01fc7da92f5185504ae0958051033504ae002812a82f337940c340a382ae0ffc3f483ed07e2007422781790c460b0418d83f7000a00a436282310d2e30540fe939101450c6e1fb868c863303443e4428fa20a442c59c9102828b0a3c0a24313896213f2181c35b06250bce013801912910a6e036829b01a50ba68d491970862467216dc36b08550b66001910c85af41b48aa915106c6404216ad06504e63c4a164c59102950a9e3c683b3170509ae0318fdc825304a41f9930084af0a541c642318c1a0e1210ac0df12b107460a781d082f30014a9281790051084615d823883c701b41da41cd839a0c020dec3031edd06ee31f853f2729067633280df054d059e1068211145504269ef8108808301047f3414da86e01ea098c541020b083c35340f982d623d2056c0750051022e88e905f2222263488a4083829e084c041896d011624fa03dc06d00f6316c5c4810502c603e40568a4701a601fc0a68131183505360568357033904160568359020904ce04a814c820b0da404a811a80f703e45c481052832306c2368a47015a01342338c5f1bd631243c183890a4603849e980b500f504162368a4701f22e240b180d300fe081c0998c1b2c760e9442087cb020a03842338c48826702b4098c3511f0d03e607c8c1b2e0602b207cc0f900da291a07cc3a3066a2e2407c813102c601fcb1d820d015a31643c7947f026625d2098c3a3066a02b404a8955029e084c0984133908207843f081bd026a5b7a098c34d0c6503d6291933328b5038e0a7901c815b2c7405680f500da32a45238c1b041a3164098878f048204cc4f285e901c504ce19b81bb17cd03d603a80f4826331640368a47012e0bccb3c860b17ce316c9308d47032d03d6056835b0e45038e056835b0e0902b6071846d148e31742338c5918921e1c07080f5081202b207acb1d012e03d403483ff024a0da207ac0e308da291c2338c4901c2317462c8787015b45cc60d80ad04ce0da40b5896100fd038e62e8c5b0f0a462c58e8c5900da291c237820f01c6306c056890d078604cc1b48523107e516c46e8bfb06fe1f3a071d355026201b407180f4826311b43c98c590f36306c523820d163a3174b788841115e1d7c3bd857306d2052c0b5936d0237053cb6540f58ebe306c056806d148e316c8c595771892516c1b440e3948e2c7462d8ca918ba03d40cb881302ce037c5f388d9252e0b4c120821b0696038a07ac46f01ea518c10d83691d5e08ec08d933d02d60894a2a8ad3262a258409841d9812e0e320a6c14f06c100362d7800d2c09) (q (ReplayFast.packedGroup 6 0x387203ec60d1f29017e1ff83f7275a016622d807700b226ac3ff83fd2696055408081cb0cfa0e1402f8289052a260412182fd2c6e01ea02fc45b039619f403b89ab0ffe1e4c0e882c90485016622d89ab0ffe0ff49a5815502820622024c02d139900c61dc9102803710e43d340198b0616342c783dd2d82006400d92dd085250ba012c031184a3ea40188c251e52055c02c92dd036e30840128031184a1e1c2338c1901c205ac08d816300be0124082405f8a4614742514059804a017c233840500b1017e0ab8c21006230943c3802508ce30640db820f031244e403a83ff005a05ac96c816312f6196460f88ad1a7900c60188b0f03720092018c02500620cb46124031ab523ea2012c02500622f0c6108c230f1606dc107805f184a44e47d4816b0236058c0e583ed01324b0c42d897b0ae611c42068c1f2496229a02fc1cb004a308407c8c1d09d6264c03d4031984619940db80df059630843c5820f135226b403e8075039602ac04c8573020a55cc4da88a7282a4ffc2d1929710564b3448285cb00be00c2055c213029e258408d818925ba05a489c806b026609a4587407d80fa308c0db8c21041e0854a2e852318320ac404ccc210202058c07d84a30a7a07cc03d8201227101f61ef807d036e308461183df015606742f4802502360262055c14f07be01d40c4811b00d602660f8913880fb308c6108101036e01f437180990a46081c07d40998cca037c3c5820f0ae625640829573136a4ffc0ed407d82c606dc06f83991842308c3c5820f135226b461291391f5205ac11d897b17be307c25188131a7a064c4ac8105114e07940198061016e057ca9640318c2e0264019807d2a5a1ed43dc92530fda031c17186a8804b3084611803100ea06dc05581e9004a0074184816301de058c0c18c20815702340438c2300ea30840db817b024a05ec0c08c2118461e2c03a81b7041e26a44d681630156044c0cc81dd05a2089c0d08c1f09462fe45b18d3d048e256410a8713252a02ec05b80dd0f520d72055c0ab011a308c610801d015e0b4407981ca815f01d40db81a70946256410a80e1178630641ff885a8157308c61081b7081a05240ee801d015e02ac16841dd82c605ec0c08c2118461e2c03a819905a2089c0d08c1f12b62fe20ccc163184206dc06c81f512b2060e291853d01f6128c3a5807a829305ec046808700ea049609d80d903062562012c0311bca02545878c2300ea06dc610820f03960ffc01281eb0426049442d846517860cc4b778bde824b058c0db8421094603be1238049817a2dda012c3ff080a072c0188de503d202545878409184601d40db8c21041e277c1128bdf2dde2f0c33c885b05e603bc21193150b1e178c29b9139004a2554383855e806305fc024809500610126024817702fa01d40db8c21041e052460e808708ce025460c8b0f26da0ffc96c86df09c6066409287c717be077494b8ef9015207fc5e14149881205fc610870509de3092018c17d00ea2c3c61081b718461024018820b0e0a44e2018c14f02c600c40a480d900f614f44ac420b8812308c03a8c21003a0ad410587051849082e0db820f0bde21a40ce8c191d7a2f0a103c2c11b6d08061f6903883af053c0eb41f980a238720f9c37b00f506a60d48705197e001474041db8b4611e20e6c28505b5054e33e82a680b7054c02d41a9820218020d1c14f05e1066e01782a08333006c10040238ede008a0bcc02f11690596017924e82bb00bc9b0410d805e1a6a07fc02f2df903460179654816b00bc685403b840e03fa003c03b000d005e0a780b506ae01344b0805b0426005c0cc96cb06b60d1c001806b020203442a982d7012e1ecc0f98c930395034614592850a56217205ac467029e016c10982e52d960d5c1ad8347000601ac19a8101013e066c1c280a502ca06a405a80970c5502d60a7805b04260b940cd80a5016a0b8402681990a464f3c00b96cb04820ae4a43870b01a224340868179034632b45da815d18d9068e6d78327107a0384411833a82f3068c0c7820502bb19141d4410d841a059c0d181790452076c10240d192c2057408680d103f2092410784ef039907e62b988ab115a208c32c831503f250f45f0406b86b6056403541af897a26c2035c06b06ae000c204814f139e100c0878ee900b6084cb6582e5004e43dc5cd81af020206b42ea83fd055a0cdc4d88d0e80d7084c1a3814f00d6518c0e542038416081c0c741d985521e8c0ec832a8187030c0b18b93017a080a0dfc1bf03c20412080c02f02010d3601784e4860741bc7cc91551a9200f44e187f722561ef41fb8405226e11d478e42bb9dfa4bda0f8c303081506e63cb802f037207c20ecc20d03b101061c182bb00810d2e02689cc85af0f2c16b4341821e20941a0412f825e3f8a122c24522510d067878765215d007600e8ea080db01b497d410980da0422045c06d0115028600e80a082cf01b40b3411d803a0472124c06d0491080600e8200866f01b41ea423b80da08ea199c01d0789030e03680c2865701b41cb432980da367a02cc06d00b105be00e816e841301b4104411f80da047a184c01d0611015e036805680ff01b403f432580da1c6a09dc01d0275007e00e801e864700747e342ab80da0aaa18fc06d063d03ce00e80f2863700743b9431980da1d12189c06d0e69) (ReplayFast.packedGroup 6 0xb40128c6d18e61cb4486402380221e6c00d83350032008c024c05115d9008e00c801b0056000c0108027005e025cb1485d7068e00b45698022805b015c21c82d4802300b4015801107ee04a400d801900060cd40139173286201245768b8f01562e2c0dc85d709de030a024c01b22e600b4015812901a207f4338866f02ba00640018335004e00bc02880972c52175c9af843912c20264189402d8036000c013802f1c1500ae20180118022182c0b08011805e006401080270a32119c008829f15da0e3458d8b2301c21e1c8b9875d004a046c4ba8162802300ac04b801101d6006a008c02b003200bc01080270a32102c9d681791a62061c08d80108057056400d40118022006e00d8021004e00bc2028519003210240949675010e45cc23383ff080a00b403a80270cfa009401580490f2601a40bc8c8f025a06c402a402b989e08146368b2301c20cf4015404982c609b40248b29067a31ca024c163121a046418f809118a5008623380210092009c011917300ba017c291854103ae020202ec35b066a063c5cb8bb516fe0384193887300ba027202fc35b066a24345bc82551706038410787870ae60414456809d0cb24b6402ec075002d014602e962680472e3c19a917306b6009402c8b9309e2243403a84ef00f6148c5c58157056205ac96e851d02e5008600c81f70036009c017805f13020064024802100a2017c0168075010e0ccc038807721e201f404b83bd011a0bdc07e807f04e2008c044879b06ce140a044c56f02da417a011c019060e4bc4011813e80ff014402f802d016d01f6013801900ba040c1928d2b071901c6013802f006206f40228e1a80bf00b403a816300a201dc024840d00322e3c57681b3170e080c08392d916a619641a6819f107e0094b788b9280a300840284059971e00940d98091170d014620481848043000c00c822b003200a400c8e55259e0124013804b005a035c2c2842921e200841998fbf23fe2e8403f83e4809301240178027242101262338076808b484c018402b98da21cc1024027804e01240008027803645cc00b89cc803700a400cc0510036273415884670c1a0254148801b004e032c0688559038e046c01581fb070a00645039391046900ae04a8960804f006c0e1802b092e009c028801b00fa1834130802f0cfa029c2028089018a029402c828100be4ee40224027804e00ac7e1801a80b3012400d405180a2006a015c01b00560d5c0288a76805708c400dc467012a00ac02c860d02f204a403e82610cfa102c00d824f1a624b8408d807122ea0b240e2401b8036183404a81ce8037183404a82910482387419a8059186200ac0d280ff0ef60b1c0bc834d00fa00bc233801b12a614644c0840d073a01dc291939101b2022c5c18b7f04aa2e14a3e84f10102154c931408b82ce24341d6818f12ce2ed45b2808b172e20f442082670172208c43b94a9297a02bc22a401b88ce025402c860d02f20d340178025003601dc9c8921b03f62e3c5ca896104da058a00dc60d00b20d340128393012a387419a802b034a03fc3bd807d04c200bc33e80b31a1e1aec79a8d8f159a0e9c4238851109615e42e385c51072497c3fc88cf03be48ec017867d20ca3db4836801b0e1a0b32059c60d00b20d340128467012a387419a802b034a00bc83980ff0ef605e4130867d170e06cc5c78245172a0384133826d0166254483240b38cba3e2c4f69120805700ac48c8a7680570fdc001840500fa02ec2d180590596098433e8467005602cc0638ec080573e3483182c31a921fbc3f99253119e0a7401590cb00ee44b2063c5a304c2332446587f9016648ec7b640b38b46098466488cb0ff2230c92985c9053a3524059807720a502ee03e8261005e19f478d8f97226a41b401985a91992104446440b384c2168c2fa88cb0ff223243de88c324be49746a4800320ca418c776801b00c20fa4b6884ff0bba13448338fe3098603c202fc5cb032901661ab8059012a3874306812901a200bcaad805f0816170416f86b3237e4fb40598e7102c902ce5708e712d0d017e30681292ab6119c02c80950d26090401783df07ee14648df8c51179a050c9c64059812a1a4c02c87930c1a034409484670556008412f8e1d00be56a4af44059812a387402c95a9018d016602c879725ea119c04a8e1d0d2604aca94839d01760744363814f0a161acc05940bb805e44347c380bb05be1acc22085532211016604a860d0d2638740688467021a56f4010825f01be016420540df88ce183409481cd04f61704359819b1ce249f2063c46700ee0254017867d0d6615840a5824281771834130802f0cfa31a402a40af82be07b2055c025171e243429180e280fb0d5c03e40998102080c05f811f046e08b43c7854128da507a03ec09900fa18347ca80ab116646fc06140ab815e4fb43598e1c80fb119c05780ab0c1a00bc03e809904d601dc0a8811b026602ec5cd407d815e1b1412084670156183401789cd04d6103403b80bb00fa027408f822d013a0204306941b2cca0c4c11b826d02f209f203ec9cd00f902ee306802f259102be017860d015600b420280ae816f00bc057d151224e018c21f93a31f2902ae04a860d03f200bc78c8f950066454416f91270b5a0f4442588cf0cfa119c15e90cf00ee44f43258e292231026602889cd005a)))) (q (q (ReplayFast.packedGroup 6 0xc69f87050016094c02e810100ea006c5da805f009a00ee0408adb1725007e02e800b803e040470589cd0016007c0808e0b2772029401d821300b60b9201dc01f02024ee4b678e0a803f007c005c1c30015007e00f803b000604043768e4c8077040401d404b8de644aa01dc00b00360cd401d964b0e0a013a01dc33503a5008e03595988017002c0808e0a8017002c1158d3f0b76007cace96c10016000c039401f801634fc011400b8006007c0c4959900661c148df83af00160bf44f3803b02023e9c25880791f31002e019802904c20a4c125810100363e9c90889710a3201c47c4800b223100ee04283291f0d007e11780750096101400180950202021c0b880d70e0a46fc159933b04b6007c0b48343224601dc087813923720c347d38e4b2422027c4d883d3052e0b84176922b10a24cb43d7911d00760cfc9ae85f304a101de04381010006028490840739a7e08ac13f8073010606240ab807700f212c40c84079a23a0b14080801a80ef3e9c88880b51c6101ce7c58f991f0e3b041cd8f7a80e3006c1628e29130e3e62029c40300a501a63f386aa80cb004c4c040638c7e006a030d44101ed004600880e680bf00440ba405d8022048202bc011075500fe0088348807b00441e5402f80222f72015c43f1911005661990628027004c058801a802700bc201805300263e6400a802b1eda58cc1fb83a11f2100ae0298e4500561014760402b84e600dc1fb925b1f19004e017840300a6005421c803f007a004c13980cd0fee1fd43f887bd1182231423a802b07d60fdc89791370dde1a8c24e85f90c7e0f82015c3f72259004e21c802f0026015c20283eb1e25004e009840507ee3c42009c03f045e100c02980150c6a004c0154057880a3c5201fc439080600cc0178053002a00fc001906f04320fdc831403f87d658cc8324015880600bc03183eb228a3e5423f803f0b8210149bb900f002a3c6201fc4031f2a41ac02b8d490fde21ec017847f00c60fac8a2803322a60adc24e900f11aa0bec87d402f8806014c01783f71f1a00fc7ca84051d8239142e489cb1ed900be01f8635088220dc8a583f7005e1bbc2028dd6807f000c01f40078066000c835800700a63e548a98033000a006c072908700ba1fd446089a3228a0fac17d914b060a43ea003c0530066001400d94a720d63e548a9900f08f6389425a805d228a1fdc00383eb229501760318ad12279014e20283f70386009c4e6805300ba085c9ab876112660b9202ec033139a101400b4059a2a61cbc88c405584e20d8a019c4050066014611783c0806700cc01f905d20de1bc4382840508a2095a01fc0510d6602c420283d700aa00fc261818880ab17047384051880a078a019d06b080a0ddc8df84051e3217048a983d70202006c072806301463e5423f8441006611d48a587bb26ee58cc460900f0dd24512027c01106960c4201fc01b005e00fc7c88f9500260fdc7c6403f803611048a1914b07ee004c898402f9f3211048a7402d80224942015c303080a1f9a013c0110395006e01391290036101478d4027a2aa12c4013906d0086006c78d817f009e0e42013c04300363c6c0bf81c3221a3e5c2029129007e455401585b10de6009a015c01b1e3610140159128804f361c42688c100a9006e0168043004e006c8a882ff2945009e8aa802d005e009c00d91512252014488682750086070c7cb80331cea15ec0ea4051805a0bfc021402f805a0b6400d91510086070c7cb803322aa169421b8050805b006c8369151005a4554377802f28220142017c02f1c1500b6016801b20da01d4b14850c805f070c021402d8086070c7cb802f22aa006c8368079006e01d4b1491510dde0fdc89a94110182019200dc01b080600ba00dc0430386100c89483fd226a006c02c910d000641b46cb88510ff200b48aa405984de41b48aa8e4109624d6c02185b10de60156a7082fd21f9010e02a800320da01648f791552252010c78d9011005e01747cb891310a21f64b28889f017a5ab202ec05500ba4544001906d00863c6c80880592252455449082652172167414c8cb7035a43f4a4689bc80bb404402c912900ba41b40218f1b0966267a02ec00300a9016602a8003008641b420191511e360964028405580860622028c3f72269010e2049011080a44a4259804306ea010c04a80030315010e0438095080a40440288409012e010c001906c808744a425991511bfa258c87e8eb30b86455402184b301362124462884d11161bbcb2881af09fa4d7417785f080a310248869011080a44a4259804322a2026c37b8851109a455438287d9118204f435f81ad0e4e446c1d78338809f1024406402fa252009c836802f20220144039804f29410146836965122a9013e03981ad139900be8aa9129004e41b472088510ff2070c016cf9708e6446a013d129004e070c28c8981005645547208847109a4974445802d228e2264260814121a2446c9088371044643f2016c02d22a2000c1fe910d226a1bcc7ed402d80225b4489a845b039500ae2589154804f01d4011c00303110086027897d0211006e89491550b6201841db4019aad21b5c98d40118022006c202846722e601d419a8021004e00bc28c839f00b1004600d801900060cd40108027005e00ac00887970f361e4c0118e4724321bbc1c696290bae) (ReplayFast.packedGroup 6 0x3e19a800d06a6009a003c00b000a0004117821d0fce1a94721800f0e5e014c00385990bde1ab2007c00b000208bc8268c88801b00341ab82eb13990036080800d0002100c130800f00363c3c4e18ec08023000411785b8801f040400d8011001e00540108015003a003c01b82612c0a1fdc42780259c8214ba00ec357045e000414a800f006e0984b0287f70f7a11d41fe911e802b00dc13096050fee1ef4007822f06ae000400a83fd05290056117800b006e098423a801480230d5c01a4007880601640034009813e0016004840300660d4c00480530012100c0198011005a002c004822f066a001417d80cf0a46004c54e40118012003e201800d845e00041ab82948013002c000822f00120984006800505f6167410887f70fae213c0878045001e38fc0c690052222176c09184af027a3534892829b024d003e004800d045e0bec087800b00020c74143400d84c2008a004c00b000208bc004800505f6010408780430a6200340974009804601140058001045e002400282fb050616741a0400982020114117801d00020a3412780090c1200f2004c00b045e167411987f51182011402e801d00020a34125821f2a1a5c0cace95990102004419780850616257c110932d02160c840258025001e002465e4045808e0bec02240478002014201ec2f522de0abc15191d32815004611786212a1a1a740e48831104a004200ec01d000a000411782fb0b3a002c01e810f008a0aec70d818d06810116087800b000208bc70d924500d240141b29126807b002c00e8005045e167417d800104c200f41418340807b00041178344806b00040c4401d803a008e0008028803b098400c4011a32a48dc8cb4001880a00440be814702ee053c000822f0632021c00c8101003a0ccc165801b0152016c30d8cbd11f24322008c00100ea008c19a835b06ae0d4c008800b005a005c39e8209010257bc42087cb17da2bb2011c40900890006011800b080a000403a810100e209c400d8409224e017c826402384c2427c005805d02fe060419a802d00ea0d1c1ad8017010200d441e880110460c3c02e8261048249e40118ba9297a2da2000c03d00ea0004038403d84c2021c204827104c642dc19a8047007a536412e86771aca068c1e6403d82d20cd479283cc804f002c0244025804a09040c78d9b16fe06a402e8bb5009a009c19a8357068e0f0c57b8b650f6620f441c85ef0b9a208cabb802f062e2e5c1708f74804f09040c78b7f041a01740a98bb5004e2bdc19e85ef015a2792013c26100322a94080801b0482063c5bf8bb500ba092c076824d16ca245c19183c3200220f40f788231f0e0c5c06a82e1060100966cd8b7f03522ed4012834722020cf457b824b003100960d48d9b031e2dfc1068057107a208c120810116ca245ca5e8ba522020d5c3d98e8128610066005802f003e0094026808100321cf40318af680330d6404a8025001656a45cd83572dbe03a401381012bae0fb403b945b00321d7c064850b00dd00960058055012a0094099811b00c1009601e800b00aa007c01795a906ae00945c2827d0f1a109c5db9375115e01e2012c02f007a002c00f808100ca0954a1b802480cb00f40058081005e007c02a95a900ca15241ab8209012a36841c5884110721f8494b8101003618fcb6f81350382078416982410526100c4f94065851e05345d140558202015201ec02f02025c0c005801b15ee00f4005873d00220134040806391262bb2030d5a9173500be005802f00c601945ab402f805e0d6403040098a7a1e2c05f8adb001201ca032c02f00c213c4ad4819680c7002c5ac402f80ce01ac032810100da018c017406584c201f4032406d84c201b2033c26100ca01ac00f85ef00f6019c0dd807d8016366c5ad407b80162d5a036cca900c901ae0058b5280cb007c080801b0016019431f8b5280cb01940058b5a80cb00b4080806100ca2f2c01381a9179a0cf4277890d01ea2f22032c1a9009a00b4080800b00c201ac0368a95121a148c032406d805a0184005806b1ca22d5a035c33d16b1019e005823680c3002c572405fa24e10fc7ca40319cd623dc7604023867a5bb200bc061002e01ac0188022802f018400b80312b31005e005805d0202006c026805f029e403c030800b00ba054c0168167075a2104080801b035a0e4c0728003002e41ac046808702f60be409d8117022a079a030c061066a0afa030c00b02b6084c4b4856e80ab00f400d402d805a06a402a800b16fd015602a8061001613c45bd406180162e0c0058b7f005a009408080610aa2019a030c02d004a04040308067809a01964e6806480c3007c03d85ef005a148c2ab81d92c1a199403680250202002c02d806116a100b6033800b005a006a03dc00b15d5017e02f85ef007901e6332881511c2241434482410bd25792004c1bf01b6037400481372a5901de1f692c280e702fc098407180623c2a02dc0130a3101560058b82808b00c402781010016592c00d867f0066043c0228e1b2256449c02a9004808b03147f18d6b20d641bc830960b1b0e4d740d7857b0d3e213439687db1116023c0a284fc806301d4018804500b6002c70d405b809e4172022c0750062013c080804509624214043817d02ee01d401883c906660c8c17480a9047e15fc826404f809e34fc00191be809f)) (q (ReplayFast.packedGroup 4 0x2e4a007c007004d0026003800106b600a2000c0070202006c005805d005a013c012800f06b605fc00b801501260204004800101a6040c2f78bb4801f001c005805d009e009403a800f0dee1c1400b825300762ed2003c03908060d5c1308101000e013c11e827f25ae566407481e30c06006401a802f00624a9401f816f13e5001e005803906ae098404a954b01d20a341978b9b0c1200640b58023059e04743b7831b0056001a01cc00b06ae02541e0818925ae552cacc82fd010222cc8df825317062ed45d080390a7a4c1c996944a80732e0cb468bbc80330b2c00c40018002586a017c2dd005d00de16581aa806b16240174033a8c600ba018c675005d00ae152802e804b00048354023849a00ba010c00120c100760008276802b00047f14013800241a2008c0011dd9003e000905c801b0004837400980023db2003c861005d001601c843b11fa1cb42be865280030404000800d004500061ad80070806002c002809f0386044429181350bd2003c19a835300120994005805d001a00b400b820902a657bc04083fb107a200441180008013002c00840018016006c2d780010b3208e43fb884f0fde206413c8009004a00c2004c00521ea44ac7c582e71dde030c0af94a8800f0024005805d0036003c000822f0386001c2eb80130055) (q (ReplayFast.packedGroup 2 0x420185e9000e002c02e802d0202059c00d8009066a000caf780210b3a003441e8841100222bc258800f002e005400880050026040c00e8241068e1c0c9ba9577006e00cc5cb401588120002007c35b0013000400386a08003001c005805d005a000401483350006009400480170102003c2f78bb51ca2) (ReplayFast.packedGroup 1 0x2c0008ca906a65a5410d93550ebe000c5db8bbd036a13bc5d54003803e0004005800306a6040400d8ca90c7e00a41a18075076201c2001d7030003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31819 : (runProg 6 (evenMask 217) (s31819,get4 s31819 0) p31819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h76 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R (R Z7083 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4752 u86 86),Z7815,(R u79 Z754 79)⟩,⟨(R u100 Z1854 100),Z5661,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2681 100),(R Z6407 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3704,Z7235,(R (R Z167 u12 12) u36 36)⟩,⟨Z1004,(R Z5080 u86 86),Z1004,Z1004⟩,⟨Z2108,(R Z5833 u112 112),Z2108,Z2108⟩,⟨Z2870,(R Z6598 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R Z375 u40 40),Z3878,(R (R (R Z7501 u24 24) u88 88) u94 94),(R Z375 u40 40)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5218 u112 112),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2300,Z6054,Z2300,Z2300⟩,⟨(R Z3119 u122 122),Z6783,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z608 76),Z4340,(R Z7629 u122 122),(R u76 Z608 76)⟩,⟨Z1508,(R Z5370 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z6200,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7106 u122 122),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4786 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R (R Z5721 u102 102) u112 112),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R Z6452 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3746,(R Z7291 u122 122),(R u65 Z221 65)⟩,⟨Z1063,(R Z5129 u102 102),Z1063,Z1063⟩,⟨Z2141,(R Z5858 u112 112),Z2141,Z2141⟩,⟨(R u49 Z2917 49),Z6668,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z429,(R Z4036 u112 112),(R (R Z7523 u24 24) u88 88),Z429⟩,⟨Z1371,(R Z5280 u102 102),Z1371,Z1371⟩,⟨Z2347,Z6096,Z2347,Z2347⟩,⟨(R u127 Z3164 127),Z6808,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4472,Z7675,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5401 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6272,Z2541,Z2541⟩,⟨Z3318,Z6969,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7159,(R u1 Z43 1)⟩,⟨Z917,Z4853,Z917,Z917⟩,⟨Z1944,(R Z5748 u112 112),Z1944,Z1944⟩,⟨Z2768,(R Z6500 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z263,Z3789,(R Z7343 u94 94),Z263⟩,⟨Z1094,(R (R Z5161 u102 102) u112 112),Z1094,Z1094⟩,⟨Z2169,Z5970,Z2169,Z2169⟩,⟨(R Z2989 u26 26),(R (R Z6717 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4186,(R (R (R Z7545 u24 24) u88 88) u122 122),(R Z484 u26 26)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5304,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2363,Z6124,Z2363,Z2363⟩,⟨(R Z3224 u122 122),Z6844,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z694,Z4552,(R Z7708 u94 94),Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5447,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),(R Z6346 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3375,Z6998,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R (R Z7205 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z970,(R Z5057 u86 86),Z970,Z970⟩,⟨(R u104 Z2009 104),(R Z5802 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2808 63),Z6563,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3831,(R Z7440 u94 94),(R u15 Z309 15)⟩,⟨Z1235,(R Z5189 u112 112),Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z6016,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,Z6738,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),(R Z4290 u86 86),(R Z7586 u94 94),(R u15 Z525 15)⟩,⟨(R u76 Z1440 76),(R (R Z5343 u86 86) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6164,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),Z6888,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4672,Z7757,(R u15 Z732 15)⟩,⟨Z1783,Z5600,Z1783,Z1783⟩,⟨(R u113 Z2634 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7036 u122 122),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3522,(R (R Z7087 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z761 15),(R Z4764 u112 112),(R Z7842 u122 122),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5686,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2689 100),Z6414,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3726,(R Z7244 u94 94),(R u100 Z177 100)⟩,⟨Z1011,(R (R Z5084 u86 86) u112 112),Z1011,Z1011⟩,⟨Z2115,(R Z5839 u112 112),Z2115,Z2115⟩,⟨(R (R Z2884 u24 24) u40 40),Z6616,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3884,(R (R Z7508 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5251,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2319,Z6063,Z2319,Z2319⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z6793 u24 24) u88 88),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4354 u112 112),(R Z7637 u94 94),(R (R u76 Z615 76) u108 108)⟩,⟨Z1515,(R (R Z5383 u86 86) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2528 113),Z6222,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,(R (R Z7127 u94 94) u122 122),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4792 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),Z5725,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),Z6460,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R (R Z7307 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1070 u86 86),Z5137,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2146,Z5868,Z2146,Z2146⟩,⟨(R u113 Z2952 113),Z6694,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4126 u86 86),(R (R Z7529 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1383,(R Z5284 u102 102),Z1383,Z1383⟩,⟨Z2351,Z6103,Z2351,Z2351⟩,⟨Z3182,Z6814,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),(R Z4517 u102 102),(R Z7687 u122 122),(R u79 Z660 79)⟩,⟨Z1629,(R Z5406 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2545 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7168,(R u65 Z63 65)⟩,⟨Z941,(R Z4870 u102 102),Z941,Z941⟩,⟨(R Z1948 u40 40),(R Z5789 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2775,(R Z6527 u94 94),Z2775,Z2775⟩⟩,⟨⟨Z275,Z3799,(R (R Z7401 u24 24) u88 88),Z275⟩,⟨(R Z1100 u24 24),Z5165,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2184 u108 108),Z5978,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3024 63),Z6721,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4228,(R (R (R Z7556 u24 24) u88 88) u122 122),(R u76 Z489 76)⟩,⟨(R u90 Z1424 90),(R Z5309 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2367,Z6134,Z2367,Z2367⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6855 u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z708,(R (R Z4608 u102 102) u112 112),(R Z7727 u94 94),Z708⟩,⟨Z1712,(R Z5475 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z7006,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R (R Z7211 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z978,Z5065,Z978,Z978⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5809 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z2823 63),Z6571,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3845,(R Z7478 u122 122),(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),(R Z5196 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,Z6023,Z2241,Z2241⟩,⟨(R u44 Z3079 44),(R Z6747 u122 122),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4298 u86 86) u112 112),Z7599,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,(R Z5350 u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6176,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z6898,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4688,Z7766,(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),(R Z5623 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,(R (R Z6387 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3464,Z7050,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3533,(R (R Z7093 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4771,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1874,Z5700,Z1874,Z1874⟩,⟨Z2695,Z6427,Z2695,Z2695⟩⟩,⟨⟨(R u76 Z184 76),Z3733,Z7261,(R u76 Z184 76)⟩,⟨(R Z1019 u88 88),(R Z5093 u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2133,Z5845,Z2133,Z2133⟩,⟨(R u104 Z2891 104),Z6624,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z400 u88 88),Z3984,(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z400 u88 88)⟩,⟨Z1355,Z5261,Z1355,Z1355⟩,⟨Z2329,Z6071,Z2329,Z2329⟩,⟨(R u63 Z3137 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4364,Z7646,(R u15 Z621 15)⟩,⟨Z1553,(R (R Z5387 u86 86) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2532 113),(R Z6230 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7134,Z35⟩,⟨Z877,(R Z4798 u86 86),Z877,Z877⟩,⟨Z1930,Z5733,Z1930,Z1930⟩,⟨(R u113 Z2745 113),Z6480,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R (R Z7311 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1075,Z5143,Z1075,Z1075⟩,⟨(R u44 Z2150 44),Z5919,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2958 113),Z6703,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R (R Z7535 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1392,(R Z5294 u112 112),Z1392,Z1392⟩,⟨Z2355,Z6112,Z2355,Z2355⟩,⟨Z3196,(R Z6818 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z683,Z4524,(R Z7693 u94 94),Z683⟩,⟨(R Z1655 u94 94),(R Z5411 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6308 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3335,(R Z6984 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7185,(R u65 Z67 65)⟩,⟨Z952,Z4877,Z952,Z952⟩,⟨Z1990,(R Z5794 u102 102),Z1990,Z1990⟩,⟨Z2790,Z6536,Z2790,Z2790⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3814,(R (R Z7409 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),(R Z5174 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z6727,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4250,(R (R Z7564 u24 24) u88 88),(R u76 Z498 76)⟩,⟨(R u90 Z1431 90),(R Z5316 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2380,Z6140,Z2380,Z2380⟩,⟨(R u63 Z3235 63),(R Z6873 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,Z4628,(R (R Z7731 u94 94) u122 122),Z719⟩,⟨(R Z1735 u36 36),Z5488,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2610 49),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,Z7014,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z7218,(R u65 Z129 65)⟩,⟨Z985,(R Z5069 u112 112),Z985,Z985⟩,⟨Z2083,(R Z5814 u102 102),Z2083,Z2083⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R (R Z7489 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),(R Z5201 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2254 44),Z6035,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3086,Z6752,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4310 u86 86),Z7608,(R u79 Z555 79)⟩,⟨(R Z1494 u94 94),(R (R Z5359 u86 86) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6180 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z6907,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4706,Z7783,(R u79 Z746 79)⟩,⟨(R u100 Z1799 100),Z5636,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2668 u36 36),(R (R Z6392 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3489,Z7069,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7099,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4780 u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1893,(R Z5717 u102 102),Z1893,Z1893⟩,⟨(R u49 Z2712 49),Z6444,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R Z7271 u122 122),(R u1 Z200 1)⟩,⟨Z1025,(R Z5118 u102 102),Z1025,Z1025⟩,⟨(R u44 Z2137 44),Z5852,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u104 Z2902 104),Z6662,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z414 1),Z4008,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u1 Z414 1)⟩,⟨Z1364,Z5267,Z1364,Z1364⟩,⟨Z2342,Z6087,Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4448,Z7656,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5394 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6248,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7146,(R u1 Z39 1)⟩,⟨(R Z889 u26 26),Z4836,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1934,Z5737,Z1934,Z1934⟩,⟨Z2756,(R Z6492 u122 122),Z2756,Z2756⟩⟩,⟨⟨Z251,Z3769,(R (R Z7318 u24 24) u88 88),Z251⟩,⟨Z1084,(R Z5157 u102 102),Z1084,Z1084⟩,⟨Z2154,Z5955,Z2154,Z2154⟩,⟨Z2977,Z6713,Z2977,Z2977⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4164,(R (R Z7540 u24 24) u88 88),(R (R Z480 u12 12) u26 26)⟩,⟨Z1401,(R Z5299 u112 112),Z1401,Z1401⟩,⟨Z2359,Z6117,Z2359,Z2359⟩,⟨Z3200,(R Z6835 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z690,(R Z4540 u112 112),(R Z7697 u94 94),Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5415 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6315,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3353,Z6992,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R Z7201 u122 122),(R u65 Z71 65)⟩,⟨Z965,(R Z4890 u112 112),Z965,Z965⟩,⟨(R Z2002 u40 40),(R (R Z5798 u102 102) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6555,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z300,Z3826,(R Z7433 u122 122),Z300⟩,⟨(R Z1177 u88 88),(R Z5183 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2198 44),Z6006,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3057 127),Z6731,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4270 u86 86),Z7576,(R u90 Z502 90)⟩,⟨(R u90 Z1435 90),(R Z5325 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6158,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3244 63),(R Z6883 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4656,(R Z7740 u122 122),(R Z723 u94 94)⟩,⟨(R u100 Z1753 100),Z5492,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2623 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7031,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3688,Z7224,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z995 u24 24),(R Z5073 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2096,Z5821,Z2096,Z2096⟩,⟨(R u127 Z2852 127),Z6591,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3868,(R (R Z7497 u24 24) u88 88),Z353⟩,⟨(R u90 Z1316 90),(R Z5205 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R (R Z6047 u24 24) u88 88),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨Z3093,Z6767,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z594 76),Z4328,Z7620,(R u76 Z594 76)⟩,⟨Z1499,(R Z5365 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6195,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z6916 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4720 u112 112),(R Z7796 u122 122),(R u79 Z750 79)⟩,⟨(R u100 Z1847 100),(R Z5654 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2672 u36 36),(R (R (R Z6398 u24 24) u88 88) u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3496,Z7076,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R (R (R Z7084 u24 24) u88 88) u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4757,(R Z7817 u122 122),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5662,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2683 100),(R Z6408 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u76 Z172 76),Z3706,Z7236,(R u76 Z172 76)⟩,⟨Z1005,(R Z5081 u86 86),Z1005,Z1005⟩,⟨Z2110,(R Z5834 u112 112),Z2110,Z2110⟩,⟨(R Z2880 u40 40),(R Z6600 u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3880,(R (R Z7502 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5238 u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2313,Z6056,Z2313,Z2313⟩,⟨(R (R Z3120 u108 108) u122 122),Z6789,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z612 76),Z4342,Z7630,(R u76 Z612 76)⟩,⟨Z1509,(R Z5371 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2525 113),Z6210,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z6937,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,Z7115,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4788 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1913,(R Z5722 u102 102),Z1913,Z1913⟩,⟨(R u113 Z2731 113),Z6455,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3747,(R Z7292 u122 122),(R u65 Z225 65)⟩,⟨Z1064,Z5131,Z1064,Z1064⟩,⟨Z2143,(R Z5863 u112 112),Z2143,Z2143⟩,⟨(R u49 Z2920 49),(R Z6670 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4044,(R (R Z7525 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1375,(R (R Z5281 u102 102) u112 112),Z1375,Z1375⟩,⟨Z2348,(R Z6098 u122 122),Z2348,Z2348⟩,⟨(R u127 Z3165 127),Z6809,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4488,(R Z7677 u122 122),(R u79 Z657 79)⟩,⟨Z1606,(R Z5402 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6280,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,Z6972,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7160,(R u1 Z44 1)⟩,⟨Z922,(R Z4855 u112 112),Z922,Z922⟩,⟨(R Z1945 u40 40),(R Z5749 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2769,(R Z6504 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z267,Z3793,(R Z7344 u94 94),Z267⟩,⟨Z1095,(R Z5162 u102 102),Z1095,Z1095⟩,⟨Z2171,(R (R Z5974 u24 24) u88 88),Z2171,Z2171⟩,⟨(R Z2990 u26 26),Z6718,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4189 u86 86),(R (R Z7553 u24 24) u88 88),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),Z5306,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2364,(R Z6128 u94 94),Z2364,Z2364⟩,⟨(R (R Z3225 u94 94) u122 122),Z6846,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z695,(R Z4592 u102 102),(R Z7709 u94 94),Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5455 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6348 u122 122),Z2594,Z2594⟩,⟨Z3378,Z6999,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R (R Z7206 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z972,Z5058,Z972,Z972⟩,⟨(R u104 Z2010 104),(R (R Z5803 u102 102) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2814 63),Z6564,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3832,(R Z7441 u94 94),(R u15 Z320 15)⟩,⟨Z1254,Z5192,Z1254,Z1254⟩,⟨(R Z2237 u108 108),Z6018,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,Z6742,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R Z4292 u86 86),Z7594,(R u15 Z531 15)⟩,⟨Z1447,(R Z5345 u86 86),Z1447,Z1447⟩,⟨Z2401,(R Z6168 u122 122),Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z6891,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4676,(R Z7758 u122 122),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),Z5601,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R (R Z7039 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R (R Z7089 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4766,(R Z7850 u122 122),(R u15 Z762 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5687,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2690 100),Z6416,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u76 Z181 76),Z3729,Z7254,(R u76 Z181 76)⟩,⟨Z1012,(R Z5085 u86 86),Z1012,Z1012⟩,⟨Z2116,Z5841,Z2116,Z2116⟩,⟨(R (R Z2885 u24 24) u40 40),Z6619,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z383 104),Z3885,(R (R Z7509 u24 24) u88 88),(R u104 Z383 104)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5255,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2326,Z6064,Z2326,Z2326⟩,⟨Z3124,(R (R Z6794 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4356 u112 112),(R Z7640 u94 94),(R (R u76 Z616 76) u108 108)⟩,⟨Z1516,(R (R Z5384 u86 86) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2529 113),Z6226,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7129,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4795 u86 86) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),Z5726,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),Z6464,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R (R Z7308 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1071 u86 86),(R Z5139 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2147 44),(R Z5869 u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2953 113),Z6695,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4130,(R (R (R Z7530 u24 24) u88 88) u122 122),(R u65 Z446 65)⟩,⟨Z1388,Z5286,Z1388,Z1388⟩,⟨Z2352,Z6108,Z2352,Z2352⟩,⟨Z3188,Z6815,Z3188,Z3188⟩⟩,⟨⟨Z669,(R Z4518 u102 102),(R Z7688 u94 94),Z669⟩,⟨(R Z1630 u24 24),(R Z5407 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R Z6981 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R (R Z7174 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z948,(R (R Z4872 u102 102) u112 112),Z948,Z948⟩,⟨(R Z1950 u40 40),(R Z5790 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2776,(R Z6528 u94 94),Z2776,Z2776⟩⟩,⟨⟨Z284,Z3800,(R (R Z7402 u24 24) u88 88),Z284⟩,⟨Z1129,Z5170,Z1129,Z1129⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5986 u94 94),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3025 63),Z6722,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4232,(R (R Z7561 u24 24) u88 88),(R u90 Z495 90)⟩,⟨(R u76 Z1426 76),Z5310,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2368,Z6135,Z2368,Z2368⟩,⟨(R (R Z3229 u94 94) u122 122),Z6861,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z712,(R Z4616 u102 102),(R Z7728 u94 94),Z712⟩,⟨Z1729,(R (R Z5477 u102 102) u112 112),Z1729,Z1729⟩,⟨(R u49 Z2598 49),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z7007,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R (R Z7212 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z979,Z5066,Z979,Z979⟩,⟨(R u104 Z2066 104),(R Z5810 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2826 63),Z6572,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3847,(R Z7485 u122 122),(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),(R Z5197 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2243 44),(R Z6026 u122 122),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3082,Z6748,Z3082,Z3082⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4300 u86 86) u112 112),Z7601,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R Z5352 u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6177 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z6899,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4692,(R Z7767 u122 122),(R u79 Z743 79)⟩,⟨Z1791,(R Z5628 u112 112),Z1791,Z1791⟩,⟨Z2652,(R (R Z6388 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3465,(R (R Z7054 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,(R (R (R Z7094 u24 24) u88 88) u122 122),(R u1 Z15 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4773,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1875,Z5701,Z1875,Z1875⟩,⟨Z2700,Z6436,Z2700,Z2700⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3735,Z7262,(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1021 u88 88),Z5095,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2134,(R Z5848 u112 112),Z2134,Z2134⟩,⟨Z2896,(R Z6626 u122 122),Z2896,Z2896⟩⟩,⟨⟨Z406,(R Z3986 u86 86),(R (R (R Z7514 u24 24) u88 88) u94 94),Z406⟩,⟨Z1356,(R Z5264 u112 112),Z1356,Z1356⟩,⟨Z2330,Z6078,Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4366,Z7649,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5388 u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6232 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,Z7135,(R u1 Z36 1)⟩,⟨(R Z886 u26 26),Z4806,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1931,(R Z5734 u112 112),Z1931,Z1931⟩,⟨Z2750,Z6482,Z2750,Z2750⟩⟩,⟨⟨Z244,Z3764,(R (R Z7314 u24 24) u88 88),Z244⟩,⟨Z1081,(R Z5144 u112 112),Z1081,Z1081⟩,⟨(R u44 Z2151 44),Z5930,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2961 u122 122),(R Z6706 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4148,(R (R Z7536 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1393,Z5295,Z1393,Z1393⟩,⟨Z2356,(R (R Z6114 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3197,Z6826,Z3197,Z3197⟩⟩,⟨⟨Z685,Z4528,(R Z7694 u94 94),Z685⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5412 u86 86) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2550 49),Z6311,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3341,(R Z6986 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R (R Z7188 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z960,(R Z4879 u112 112),Z960,Z960⟩,⟨(R Z1998 u40 40),(R Z5795 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2800 u102 102),Z6539,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3816,(R (R (R Z7410 u24 24) u88 88) u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),Z5175,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2191 44),Z5995,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3050 127),Z6728,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4254 u86 86),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5318 u86 86) u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2381,Z6148,Z2381,Z2381⟩,⟨(R u63 Z3237 63),Z6878,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4636 u112 112),(R (R Z7732 u94 94) u122 122),(R Z720 u94 94)⟩,⟨(R Z1736 u36 36),Z5489,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2619,(R (R Z6362 u24 24) u88 88),Z2619,Z2619⟩,⟨Z3413,(R Z7015 u122 122),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z7219,(R u65 Z130 65)⟩,⟨Z986,Z5070,Z986,Z986⟩,⟨Z2084,(R Z5816 u102 102),Z2084,Z2084⟩,⟨(R u127 Z2841 127),Z6587,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u79 Z344 79)⟩,⟨(R u90 Z1267 90),(R Z5202 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6040,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u44 Z3087 44),Z6754,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4318,Z7609,(R u79 Z556 79)⟩,⟨(R Z1495 u94 94),(R Z5361 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2478 u40 40),Z6182,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),Z6908,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4712 u112 112),Z7784,(R u79 Z747 79)⟩,⟨(R u100 Z1800 100),Z5637,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2669,(R (R Z6394 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3491,Z7072,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,Z7101,(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4781,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1894,(R Z5718 u102 102),Z1894,Z1894⟩,⟨(R u49 Z2717 49),(R Z6446 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,Z7280,(R u1 Z201 1)⟩,⟨Z1045,Z5120,Z1045,Z1045⟩,⟨(R u44 Z2138 44),(R Z5853 u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2907 u88 88),Z6663,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4016 u102 102),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u1 Z415 1)⟩,⟨Z1366,(R Z5277 u102 102),Z1366,Z1366⟩,⟨Z2343,Z6088,Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4456 u112 112),Z7665,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5397 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z6256,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),Z6962,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7148,(R u1 Z40 1)⟩,⟨(R u90 Z904 90),Z4847,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1941,(R Z5739 u112 112),Z1941,Z1941⟩,⟨Z2761,(R Z6495 u94 94),Z2761,Z2761⟩⟩,⟨⟨Z258,Z3771,(R (R (R Z7319 u24 24) u88 88) u122 122),Z258⟩,⟨Z1085,(R Z5158 u102 102),Z1085,Z1085⟩,⟨Z2155,Z5959,Z2155,Z2155⟩,⟨Z2986,Z6714,Z2986,Z2986⟩⟩,⟨⟨(R Z481 u12 12),Z4168,(R (R Z7542 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1403,Z5300,Z1403,Z1403⟩,⟨Z2360,Z6118,Z2360,Z2360⟩,⟨Z3201,(R Z6837 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z691,Z4544,(R Z7702 u94 94),Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5416 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),Z6328,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3355,Z6993,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z87,Z3649,(R (R Z7202 u24 24) u88 88),Z87⟩,⟨Z966,(R Z4894 u112 112),Z966,Z966⟩,⟨(R u104 Z2004 104),(R Z5799 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6556,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3828,(R Z7434 u94 94),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),Z5185,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2215,Z6007,Z2215,Z2215⟩,⟨(R u127 Z3061 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4272 u86 86),(R Z7579 u94 94),(R u90 Z504 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5326 u86 86),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6159,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3247 63),Z6884,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4660 u112 112),Z7742,(R u15 Z726 15)⟩,⟨(R u100 Z1754 100),Z5493,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2624 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,Z7032,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3697,(R Z7226 u122 122),(R Z164 u36 36)⟩,⟨Z998,(R Z5075 u86 86),Z998,Z998⟩,⟨Z2104,(R Z5824 u112 112),Z2104,Z2104⟩,⟨Z2855,Z6594,Z2855,Z2855⟩⟩,⟨⟨Z354,Z3873,(R (R Z7498 u24 24) u88 88),Z354⟩,⟨(R u90 Z1317 90),(R Z5206 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R (R Z6048 u24 24) u88 88),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3106,(R Z6768 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z599 76),(R Z4334 u102 102),Z7621,(R u76 Z599 76)⟩,⟨Z1502,(R Z5366 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2515 49),Z6196,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R (R Z6918 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),Z4731,Z7805,(R u79 Z751 79)⟩,⟨(R u100 Z1848 100),Z5655,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2673 u36 36),(R (R (R Z6399 u24 24) u88 88) u122 122),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3498,Z7078,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R (R Z7085 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4759 u102 102),Z7837,(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5678 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2685 100),Z6411,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u76 Z175 76),Z3719,(R Z7237 u122 122),(R u76 Z175 76)⟩,⟨Z1006,(R Z5082 u86 86),Z1006,Z1006⟩,⟨Z2112,Z5837,Z2112,Z2112⟩,⟨(R (R Z2882 u24 24) u40 40),Z6608,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3881,(R (R Z7503 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5240,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2317,(R Z6059 u94 94),Z2317,Z2317⟩,⟨(R (R Z3121 u108 108) u122 122),Z6791,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4344,(R Z7631 u122 122),(R (R u76 Z613 76) u108 108)⟩,⟨Z1510,(R Z5372 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6212,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z6940,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7118 u94 94),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4790 u86 86) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5723 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),Z6456,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R (R Z7293 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1065,(R Z5134 u112 112),Z1065,Z1065⟩,⟨Z2144,(R Z5864 u112 112),Z2144,Z2144⟩,⟨(R u49 Z2921 49),(R Z6672 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4122,(R (R Z7527 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1376,(R Z5282 u102 102),Z1376,Z1376⟩,⟨Z2349,(R Z6100 u122 122),Z2349,Z2349⟩,⟨(R u127 Z3166 127),Z6810,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4492,Z7685,(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),(R (R Z5404 u86 86) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),Z6288,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6974,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7161,(R u1 Z45 1)⟩,⟨Z925,Z4857,Z925,Z925⟩,⟨(R Z1946 u40 40),Z5750,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2773,(R Z6512 u94 94),Z2773,Z2773⟩⟩,⟨⟨Z270,Z3794,(R (R Z7399 u24 24) u88 88),Z270⟩,⟨Z1096,(R Z5163 u102 102),Z1096,Z1096⟩,⟨Z2180,(R (R Z5975 u24 24) u88 88),Z2180,Z2180⟩,⟨(R Z2991 u26 26),Z6719,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4190 u86 86),(R (R Z7554 u24 24) u88 88),(R u76 Z486 76)⟩,⟨(R u90 Z1422 90),(R Z5307 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2365,Z6131,Z2365,Z2365⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6847 u122 122),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z702,(R Z4596 u102 102),(R Z7720 u94 94),Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5457,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R Z7000 u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R (R Z7207 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z973,Z5062,Z973,Z973⟩,⟨Z2029,(R Z5805 u102 102),Z2029,Z2029⟩,⟨(R u63 Z2815 63),(R Z6566 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,Z7445,(R u79 Z328 79)⟩,⟨(R Z1256 u26 26),(R Z5193 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2238 u108 108),Z6019,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3073,Z6744,Z3073,Z3073⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4294 u86 86),Z7595,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,(R (R Z5348 u86 86) u112 112),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6172,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z6892,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4680 u112 112),Z7763,(R u15 Z739 15)⟩,⟨(R Z1787 u36 36),(R Z5604 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7040,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R (R Z7091 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4767,(R Z7852 u122 122),(R u15 Z766 15)⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨(R u100 Z2692 100),Z6425,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3730,Z7255,(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1017 u88 88),(R Z5086 u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2130,Z5842,Z2130,Z2130⟩,⟨Z2886,Z6622,Z2886,Z2886⟩⟩,⟨⟨(R u104 Z392 104),Z3886,(R (R Z7510 u24 24) u88 88),(R u104 Z392 104)⟩,⟨Z1341,Z5256,Z1341,Z1341⟩,⟨Z2327,Z6067,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4358,(R (R Z7642 u94 94) u122 122),(R (R u76 Z617 76) u108 108)⟩,⟨Z1520,(R (R Z5385 u86 86) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z6227,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7131,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4796 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5731,Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6470,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),Z5141,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2148 44),(R Z5871 u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2955 113),Z6696,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R (R Z7531 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1389,(R Z5288 u112 112),Z1389,Z1389⟩,⟨Z2353,Z6110,Z2353,Z2353⟩,⟨Z3194,Z6816,Z3194,Z3194⟩⟩,⟨⟨Z671,(R Z4519 u102 102),(R Z7689 u94 94),Z671⟩,⟨(R Z1631 u24 24),(R (R Z5408 u86 86) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2547 49),Z6298,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z6982 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7176,(R u65 Z65 65)⟩,⟨Z949,(R Z4874 u102 102),Z949,Z949⟩,⟨Z1977,(R Z5791 u102 102),Z1977,Z1977⟩,⟨Z2778,(R (R Z6532 u94 94) u122 122),Z2778,Z2778⟩⟩,⟨⟨(R Z294 u86 86),Z3810,(R (R Z7407 u24 24) u88 88),(R Z294 u86 86)⟩,⟨Z1141,Z5172,Z1141,Z1141⟩,⟨(R (R Z2186 u108 108) u122 122),Z5991,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3037 63),Z6723,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4238 u112 112),(R (R Z7562 u24 24) u88 88),(R u76 Z496 76)⟩,⟨(R u76 Z1428 76),Z5311,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2369,Z6136,Z2369,Z2369⟩,⟨(R u63 Z3232 63),(R Z6862 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,(R Z4618 u102 102),(R (R Z7729 u94 94) u122 122),Z715⟩,⟨(R Z1733 u36 36),(R Z5479 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2606 49),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3399,Z7010,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R (R Z7213 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z980,Z5067,Z980,Z980⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5812 u102 102) u112 112),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2834 127),Z6578,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,(R Z7487 u122 122),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),(R (R Z5199 u86 86) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2245 44),(R Z6028 u122 122),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3083 44),(R (R Z6750 u24 24) u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4306 u86 86),Z7602,(R u79 Z550 79)⟩,⟨Z1471,(R (R Z5354 u86 86) u102 102),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6178 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4696 u112 112),(R Z7768 u122 122),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),(R Z5634 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2656,(R (R Z6390 u24 24) u88 88),Z2656,Z2656⟩,⟨Z3467,Z7065,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,Z7097,(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4775 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,(R Z5704 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z6438,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3737,(R Z7264 u122 122),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1022 u88 88),(R Z5098 u112 112),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2135,(R Z5849 u112 112),Z2135,Z2135⟩,⟨(R u104 Z2897 104),(R Z6628 u122 122),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4000,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u1 Z408 1)⟩,⟨Z1362,Z5265,Z1362,Z1362⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨(R u127 Z3151 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4428,Z7650,(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5389 u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,(R Z7136 u122 122),(R u1 Z37 1)⟩,⟨Z887,Z4827,Z887,Z887⟩,⟨Z1932,Z5735,Z1932,Z1932⟩,⟨Z2753,Z6486,Z2753,Z2753⟩⟩,⟨⟨Z247,Z3765,(R (R Z7316 u24 24) u88 88),Z247⟩,⟨Z1082,Z5146,Z1082,Z1082⟩,⟨(R u44 Z2152 44),(R Z5950 u122 122),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2968,(R Z6710 u122 122),Z2968,Z2968⟩⟩,⟨⟨Z459,(R Z4154 u102 102),(R (R Z7537 u24 24) u88 88),Z459⟩,⟨Z1394,Z5296,Z1394,Z1394⟩,⟨Z2357,(R (R Z6115 u24 24) u88 88),Z2357,Z2357⟩,⟨Z3198,Z6827,Z3198,Z3198⟩⟩,⟨⟨Z688,Z4532,(R Z7695 u94 94),Z688⟩,⟨(R Z1657 u88 88),(R (R Z5413 u86 86) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2551 49),Z6312,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,(R Z6988 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,Z7194,(R u65 Z69 65)⟩,⟨Z962,Z4887,Z962,Z962⟩,⟨(R Z1999 u40 40),(R Z5796 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2801 u86 86),Z6540,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3817,Z7420,(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,Z5176,Z1168,Z1168⟩,⟨(R u44 Z2193 44),Z5996,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3051 127),Z6729,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4262 u86 86),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u76 Z500 76)⟩,⟨(R u90 Z1433 90),(R Z5320 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2384,Z6155,Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z6879,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4644,Z7733,(R Z721 u94 94)⟩,⟨Z1737,(R Z5490 u112 112),Z1737,Z1737⟩,⟨(R u113 Z2621 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7024,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7221,Z141⟩,⟨Z990,Z5071,Z990,Z990⟩,⟨Z2086,Z5817,Z2086,Z2086⟩,⟨(R u127 Z2847 127),Z6588,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,(R (R Z7491 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),(R Z5203 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6043,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u44 Z3088 44),Z6761,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4322,(R Z7611 u122 122),(R u79 Z557 79)⟩,⟨(R Z1496 u94 94),(R Z5362 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2509 49),Z6184,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z6911,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4716 u112 112),Z7791,(R u79 Z748 79)⟩,⟨Z1817,Z5645,Z1817,Z1817⟩,⟨(R Z2670 u36 36),(R (R Z6395 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3493,Z7073,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,Z7103,(R u65 Z22 65)⟩,⟨(R u79 Z792 79),Z4782,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1896,(R Z5719 u102 102),Z1896,Z1896⟩,⟨(R u49 Z2718 49),(R Z6448 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3742,Z7287,(R u1 Z211 1)⟩,⟨Z1046,Z5125,Z1046,Z1046⟩,⟨(R u44 Z2139 44),Z5855,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2912,Z6666,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z420 1),Z4024,(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R u1 Z420 1)⟩,⟨Z1369,(R Z5278 u102 102),Z1369,Z1369⟩,⟨Z2344,Z6091,Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4466,(R Z7666 u122 122),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5399 u86 86) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6260,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u112 112),Z6965,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7149,(R u1 Z41 1)⟩,⟨(R u90 Z905 90),(R Z4850 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1942,Z5740,Z1942,Z1942⟩,⟨Z2762,(R Z6496 u94 94),Z2762,Z2762⟩⟩,⟨⟨Z261,Z3773,Z7333,Z261⟩,⟨Z1086,(R Z5159 u102 102),Z1086,Z1086⟩,⟨Z2156,Z5962,Z2156,Z2156⟩,⟨(R Z2987 u26 26),Z6715,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4176 u112 112),(R (R Z7543 u24 24) u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨Z1412,Z5301,Z1412,Z1412⟩,⟨Z2361,Z6119,Z2361,Z2361⟩,⟨Z3211,Z6840,Z3211,Z3211⟩⟩,⟨⟨Z692,Z4548,(R (R Z7704 u94 94) u122 122),Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),Z6336,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R (R Z7203 u24 24) u88 88),Z88⟩,⟨Z967,(R Z4899 u112 112),Z967,Z967⟩,⟨(R u104 Z2006 104),(R Z5800 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6558,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3829,(R Z7435 u94 94),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),Z5186,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2229,Z6014,Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z6735,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R (R Z4278 u86 86) u102 102),(R Z7584 u94 94),Z512⟩,⟨(R u76 Z1437 76),(R Z5340 u86 86),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2397 u112 112),Z6162,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3248 127),Z6886,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4664,(R Z7747 u122 122),(R u15 Z728 15)⟩,⟨(R Z1763 u102 102),Z5506,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2632 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z7034,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3699,(R Z7227 u94 94),(R (R Z165 u12 12) u36 36)⟩,⟨Z999,(R Z5077 u86 86),Z999,Z999⟩,⟨Z2105,Z5826,Z2105,Z2105⟩,⟨Z2859,Z6595,Z2859,Z2859⟩⟩,⟨⟨Z364,Z3874,(R (R Z7499 u24 24) u88 88),Z364⟩,⟨(R u90 Z1322 90),(R Z5207 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6051,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨Z3115,Z6776,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z602 76),(R Z4336 u102 102),(R Z7622 u122 122),(R u76 Z602 76)⟩,⟨Z1503,(R Z5367 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6198,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z6920,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4732,Z7806,(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5656,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2678,(R (R (R Z6400 u24 24) u88 88) u122 122),Z2678,Z2678⟩,⟨Z3500,Z7079,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R (R Z7086 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4761,(R Z7839 u122 122),(R u15 Z760 15)⟩,⟨(R u100 Z1860 100),(R Z5679 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2687 100),Z6412,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3725,(R Z7240 u94 94),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1010,(R Z5083 u86 86),Z1010,Z1010⟩,⟨Z2113,Z5838,Z2113,Z2113⟩,⟨(R (R Z2883 u24 24) u40 40),Z6615,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3882,(R (R Z7504 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5243 u112 112),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2318,(R Z6060 u94 94),Z2318,Z2318⟩,⟨(R Z3122 u108 108),(R Z6792 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4350,(R Z7633 u94 94),(R (R u76 Z614 76) u108 108)⟩,⟨Z1514,(R (R Z5382 u86 86) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2527 113),Z6220,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7126 u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4791 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5724 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2733 113),Z6459,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R Z7296 u94 94),(R u65 Z227 65)⟩,⟨Z1069,Z5136,Z1069,Z1069⟩,⟨Z2145,(R Z5865 u112 112),Z2145,Z2145⟩,⟨(R u49 Z2932 49),Z6691,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4124,(R (R Z7528 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1382,(R Z5283 u102 102),Z1382,Z1382⟩,⟨Z2350,Z6102,Z2350,Z2350⟩,⟨Z3177,Z6812,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z4500 u112 112),(R Z7686 u122 122),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R Z5405 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6292 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z6979,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7167,(R u65 Z62 65)⟩,⟨Z940,(R Z4869 u102 102),Z940,Z940⟩,⟨(R Z1947 u40 40),Z5752,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2774,(R Z6520 u94 94),Z2774,Z2774⟩⟩,⟨⟨Z272,Z3797,(R (R (R Z7400 u24 24) u88 88) u94 94),Z272⟩,⟨(R Z1097 u24 24),(R Z5164 u102 102),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5976 u24 24) u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3018,(R Z6720 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4191 u86 86),(R (R Z7555 u24 24) u88 88),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5308 u112 112),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2366,Z6132,Z2366,Z2366⟩,⟨(R Z3227 u94 94),Z6854,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z706,(R Z4600 u102 102),(R (R Z7722 u94 94) u122 122),Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5474 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,Z7001,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R (R Z7209 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z974,(R Z5064 u102 102),Z974,Z974⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5807 u102 102) u112 112),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z2820 63),(R Z6568 u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3843,(R Z7460 u122 122),(R u79 Z331 79)⟩,⟨(R Z1257 u26 26),(R Z5195 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2240 u108 108),Z6022,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3074 44),Z6746,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4297 u86 86) u112 112),Z7597,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1454,(R Z5349 u86 86),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6174,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z6893,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4684,(R Z7765 u122 122),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),(R Z5618 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,(R (R Z6386 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3462,Z7043,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R (R Z7092 u24 24) u88 88),(R u1 Z11 1)⟩,⟨(R u15 Z767 15),(R Z4768 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,(R Z5698 u112 112),Z1873,Z1873⟩,⟨(R u100 Z2693 100),Z6426,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3732,(R Z7256 u122 122),(R u100 Z183 100)⟩,⟨(R Z1018 u88 88),(R Z5087 u86 86),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2131,(R Z5843 u112 112),Z2131,Z2131⟩,⟨(R u104 Z2888 104),Z6623,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3930,(R (R (R Z7511 u24 24) u88 88) u122 122),(R u104 Z394 104)⟩,⟨Z1343,(R Z5259 u102 102),Z1343,Z1343⟩,⟨Z2328,Z6068,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4362,Z7644,Z618⟩,⟨(R Z1525 u26 26),(R (R (R Z5386 u86 86) u102 102) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2531 113),Z6228,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7133,(R u65 Z34 65)⟩,⟨Z864,(R Z4797 u86 86),Z864,Z864⟩,⟨Z1929,Z5732,Z1929,Z1929⟩,⟨(R u113 Z2744 113),Z6472,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R (R Z7310 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1074 u86 86),Z5142,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2149 44),Z5872,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2956 113),(R Z6700 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4142,(R (R Z7533 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1390,Z5292,Z1390,Z1390⟩,⟨Z2354,Z6111,Z2354,Z2354⟩,⟨Z3195,(R Z6817 u122 122),Z3195,Z3195⟩⟩,⟨⟨Z677,(R Z4520 u102 102),(R Z7691 u94 94),Z677⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5409 u86 86),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2548 49),Z6302,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3328,(R Z6983 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R Z7177 u94 94),(R u65 Z66 65)⟩,⟨Z950,(R Z4875 u102 102),Z950,Z950⟩,⟨Z1989,(R (R Z5792 u102 102) u112 112),Z1989,Z1989⟩,⟨Z2781,Z6535,Z2781,Z2781⟩⟩,⟨⟨(R Z295 u102 102),Z3813,(R (R Z7408 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1142,Z5173,Z1142,Z1142⟩,⟨(R (R Z2188 u108 108) u122 122),Z5992,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3045 127),Z6725,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4240 u112 112),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u76 Z1430 76),Z5312,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2371,Z6139,Z2371,Z2371⟩,⟨(R u63 Z3234 63),Z6872,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4624,(R Z7730 u94 94),(R Z718 u94 94)⟩,⟨(R Z1734 u36 36),Z5481,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2608 49),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3403,Z7012,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R (R (R Z7214 u24 24) u88 88) u122 122),(R u65 Z128 65)⟩,⟨Z984,Z5068,Z984,Z984⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z5813 u102 102) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z2837 127),Z6579,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3849,(R Z7488 u122 122),(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),(R Z5200 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2248 44),Z6031,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3085 44),Z6751,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4308 u86 86),(R Z7604 u122 122),(R u79 Z551 79)⟩,⟨Z1491,(R Z5356 u86 86),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6179 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6905,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4704,Z7774,(R u79 Z745 79)⟩,⟨(R u100 Z1798 100),Z5635,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2665,(R (R Z6391 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3488,(R (R Z7068 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,Z7098,(R u65 Z19 65)⟩,⟨(R u79 Z787 79),Z4777,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1892,Z5707,Z1892,Z1892⟩,⟨(R u49 Z2707 49),Z6442,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3738,Z7268,Z194⟩,⟨Z1023,Z5116,Z1023,Z1023⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨(R u104 Z2899 104),Z6660,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z411 1),Z4002,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u1 Z411 1)⟩,⟨Z1363,Z5266,Z1363,Z1363⟩,⟨Z2341,Z6080,Z2341,Z2341⟩,⟨(R u127 Z3152 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4444,(R Z7651 u122 122),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5393 u86 86) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7142,(R u1 Z38 1)⟩,⟨(R Z888 u26 26),Z4831,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1933,Z5736,Z1933,Z1933⟩,⟨Z2755,(R Z6490 u122 122),Z2755,Z2755⟩⟩,⟨⟨Z249,Z3767,(R (R Z7317 u24 24) u88 88),Z249⟩,⟨Z1083,Z5147,Z1083,Z1083⟩,⟨Z2153,Z5954,Z2153,Z2153⟩,⟨Z2971,(R Z6712 u122 122),Z2971,Z2971⟩⟩,⟨⟨Z466,(R Z4156 u102 102),(R (R (R Z7538 u24 24) u88 88) u122 122),Z466⟩,⟨Z1399,Z5297,Z1399,Z1399⟩,⟨Z2358,(R (R Z6116 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3199,(R Z6829 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z689,Z4536,(R (R Z7696 u94 94) u122 122),Z689⟩,⟨Z1659,(R (R Z5414 u86 86) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2568 113),Z6314,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R Z6989 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,Z7198,(R u65 Z70 65)⟩,⟨Z964,Z4889,Z964,Z964⟩,⟨(R Z2001 u40 40),(R Z5797 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6548,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3823,Z7421,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z5177,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2197 44),Z5998,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3056 127),(R Z6730 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4266 u86 86),(R Z7567 u94 94),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z5323 u86 86) u112 112),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2393,Z6156,Z2393,Z2393⟩,⟨(R u63 Z3241 63),Z6881,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4652,Z7739,(R Z722 u94 94)⟩,⟨(R u100 Z1752 100),Z5491,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2622 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7025,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z153,Z3686,Z7223,Z153⟩,⟨(R Z992 u24 24),Z5072,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2095,(R Z5819 u112 112),Z2095,Z2095⟩,⟨(R u127 Z2850 127),Z6590,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3866,(R (R Z7495 u24 24) u88 88),Z349⟩,⟨Z1287,(R (R Z5204 u86 86) u112 112),Z1287,Z1287⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z6046 u24 24) u88 88),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u44 Z3091 44),(R (R Z6765 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u76 Z593 76),Z4326,Z7619,(R u76 Z593 76)⟩,⟨(R Z1497 u94 94),(R (R Z5364 u86 86) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2511 49),Z6194,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),Z6914,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4718 u112 112),(R Z7795 u122 122),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5648 u112 112),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2671 u36 36),(R (R Z6396 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3495,Z7074,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z7104,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4784 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5720 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R Z6450 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3745,Z7290,(R u1 Z213 1)⟩,⟨Z1048,Z5127,Z1048,Z1048⟩,⟨(R u44 Z2140 44),Z5856,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2914 49),Z6667,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4028,(R (R Z7522 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1370,(R Z5279 u102 102),Z1370,Z1370⟩,⟨Z2345,Z6095,Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z6807 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4470,Z7674,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5400 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6264,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z6968,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z7150,(R u1 Z42 1)⟩,⟨(R Z913 u86 86),Z4852,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1943,(R Z5747 u112 112),Z1943,Z1943⟩,⟨Z2767,(R Z6498 u94 94),Z2767,Z2767⟩⟩,⟨⟨Z262,Z3774,Z7340,Z262⟩,⟨Z1093,(R Z5160 u102 102),Z1093,Z1093⟩,⟨Z2167,Z5968,Z2167,Z2167⟩,⟨(R Z2988 u26 26),Z6716,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4184,(R (R Z7544 u24 24) u88 88),(R (R Z483 u12 12) u26 26)⟩,⟨(R (R Z1417 u12 12) u26 26),(R Z5303 u112 112),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2362,Z6120,Z2362,Z2362⟩,⟨Z3217,Z6842,Z3217,Z3217⟩⟩,⟨⟨Z693,Z4550,(R Z7706 u94 94),Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2574 113),Z6344,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3359,Z6997,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u1 Z91 1)⟩,⟨Z969,(R Z4900 u112 112),Z969,Z969⟩,⟨(R u104 Z2007 104),(R Z5801 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2806,Z6559,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3830,(R Z7438 u94 94),(R u15 Z308 15)⟩,⟨Z1181,(R Z5188 u112 112),Z1181,Z1181⟩,⟨Z2230,Z6015,Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R Z6737 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4288 u86 86),(R Z7585 u94 94),(R u15 Z524 15)⟩,⟨(R u76 Z1439 76),(R Z5341 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6163,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4668,Z7755,(R u15 Z730 15)⟩,⟨Z1765,(R Z5599 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R Z7035 u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3703,Z7228,(R (R Z166 u12 12) u36 36)⟩,⟨Z1000,(R (R Z5079 u86 86) u102 102),Z1000,Z1000⟩,⟨Z2107,(R Z5828 u112 112),Z2107,Z2107⟩,⟨Z2860,Z6596,Z2860,Z2860⟩⟩,⟨⟨(R Z374 u24 24),Z3875,(R (R (R Z7500 u24 24) u88 88) u122 122),(R Z374 u24 24)⟩,⟨(R u90 Z1328 90),Z5215,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2295,Z6052,Z2295,Z2295⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6779 u24 24) u88 88),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z605 76),Z4338,Z7627,(R u76 Z605 76)⟩,⟨Z1504,(R (R Z5369 u86 86) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2522 49),Z6199,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3266 63),Z6929,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4751,(R Z7807 u122 122),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5659 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2679 100),(R Z6405 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3505,(R (R Z7082 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31819 ok31819)
