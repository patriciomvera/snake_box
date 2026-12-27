import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s29315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 7674737355146901635140) (lf 57349)) (node (lf 30239321546759) (lf 113260972589096) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035941177349128326) (lf 990866691188293640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925283) (lf 6125057699778824273932) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3178845) (lf 5033517067) (lf 5033517067)) (node (lf 1351139265865875468) (lf 123159530176596) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 53331750412365) (lf 1099000914557960212) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 103364025614356) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 12886237248) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9298167915131978907694) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330785989) (lf 882806688410271800) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 7674692301558441803812) (lf 16577880247) (lf 16577880247))) (node (node (lf 121508719763613) (lf 981901280086278228) (lf 121508719763613) (lf 121508719763613)) (node (lf 8389140541) (lf 1135023662652096588) (lf 8389140541) (lf 8389140541)) (node (lf 68725718605853) (lf 81372987424776) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 134153036005436) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1335443) (lf 3391797) (lf 8707800062571324244042) (lf 1335443)) (node (lf 8486322021408760414342) (lf 138550143057966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233316286277107722) (lf 828739303625916428) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906676933) (lf 7674611223571009454092) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167620109) (lf 3441009) (lf 5167620109) (lf 5167620109)) (node (lf 1466419) (lf 756690502795198492) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 945846088077295652) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 7748461254658811691028) (lf 1990771) (lf 1990771))) (node (node (lf 954848892909928580) (lf 16913031292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023593) (lf 123151745384500) (lf 66524816023593) (lf 66524816023593)) (node (lf 1761367) (lf 891820491177246788) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9002947946860493013028) (lf 2056315) (lf 2056315))) (node (node (lf 221199) (lf 123154966773776) (lf 221199) (lf 221199)) (node (lf 532543) (lf 8265096221399022469198) (lf 532543) (lf 532543)) (node (lf 123709890977949) (lf 8707601867903835865096) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 134154378182736) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 117659958689846) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625469003) (lf 1062972117002059788) (lf 59929625469003) (lf 59929625469003)) (node (lf 16711999657) (lf 7231970430594467725324) (lf 16711999657) (lf 16711999657))) (node (node (lf 11745239183) (lf 3219847) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 927827290380402716) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211795902611) (lf 14966734898) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867061) (lf 91270471270436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959644179) (lf 119859854393396) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550665770) (lf 9150539923744552026166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120967255) (lf 936857580520210502) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366077) (lf 108863060230186) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564815) (lf 963849490866470928) (lf 1564815) (lf 1564815)) (node (lf 869299194305118368) (lf 1008923971792142422) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 778331) (lf 115457848393736) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 9002902918560800620594) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 136352327729216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300615) (lf 882786897200971796) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 8707809035685718540300) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817677) (lf 878307490117713936) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987297813) (lf 864783491727261736) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995625029) (lf 14765514844) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 114360215797796) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51131384569869) (lf 1008913531800387648) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 9298113881832055013440) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855819) (lf 990906273606893648) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 129754318340146) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 303139) (lf 981863891120898064) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 12818907144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564843680) (lf 9002857859474782650376) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490065) (lf 7453367414664683094076) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 8117477227315245695044) (lf 1106053)) (node (lf 56628003266567) (lf 123156577386536) (lf 56628003266567) (lf 56628003266567)) (node (lf 4765294601) (lf 1099000913752653832) (lf 4765294601) (lf 4765294601)) (node (lf 8929278100447367282850) (lf 6936714439023520940044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 123159664394326) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583965263) (lf 1004400584444756004) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 115458653700116) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 13826023502) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 100063074762804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 1062950674377728056) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150697582724241866934) (lf 7305793448880598712356) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719730829) (lf 1135023667417153620) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 1117010363385823308) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057741) (lf 9002677715489687502856) (lf 68725987057741) (lf 68725987057741)) (node (lf 974959) (lf 120959433146436) (lf 974959) (lf 974959)))) (node (node (node (lf 872488965) (lf 3424567) (lf 8117513262709334491216) (lf 872488965)) (node (lf 22542605918217) (lf 13825065012) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509461643) (lf 891789698409218060) (lf 129206509461643) (lf 129206509461643)) (node (lf 15369543845) (lf 103363488743436) (lf 15369543845) (lf 15369543845))) (node (node (lf 702640716170477700) (lf 3539313) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 837755296490618908) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15034097870) (lf 1062972118612672548) (lf 15034097870) (lf 15034097870)) (node (lf 16577896691) (lf 7453367392674450538516) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558702747780) (lf 107213658619944) (lf 116558702747780) (lf 116558702747780)) (node (lf 136902151184567) (lf 113257214492724) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 1004413780731969604) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 9003001990056021557284) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319067) (lf 7895909104260166680592) (lf 1319067) (lf 1319067)) (node (lf 1581247) (lf 9150548944137946316878) (lf 1581247) (lf 1581247)) (node (lf 139103322218709) (lf 93467615510536) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958079) (lf 129757136912476) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 138550679928886) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 1004392886789505044) (lf 59928820162629) (lf 59928820162629)) (node (lf 15436906664) (lf 8707709956493916209164) (lf 15436906664) (lf 15436906664))) (node (node (lf 11745222791) (lf 3441021) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 1008892084881031196) (lf 29140480991253) (lf 29140480991253)) (node (lf 133605092909203) (lf 14966816828) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 6789167521225479897124) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550643867) (lf 13087146036) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 927847081589702720) (lf 103916399648923) (lf 103916399648923)) (node (lf 991317) (lf 1099000917913403462) (lf 991317) (lf 991317)) (node (lf 114852675792889672658288700) (lf 134151828045866) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214830097) (lf 7822347307946563190800) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231119008) (lf 1008926170815397978) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1827035) (lf 6936777487219280986120) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 9003001997752602951730) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3195219) (lf 1122313) (lf 1122313)) (node (lf 7315218469) (lf 14362001484) (lf 7315218469) (lf 7315218469)) (node (lf 114912858267791) (lf 909808494965243924) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936828446616682632) (lf 1008895936393117712) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 1134999473396023336) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 16375513183) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004498644) (lf 6789203550022498926628) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 85837127663781805736280076) (lf 116559171977292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 1135012667536048192) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 1062964968028889170) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 108863999754296) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351843) (lf 100066027552796) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 1004403881100640264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106994141370981130044981282) (lf 9002893888271801679880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 8707746011679214305340) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 8117513256112264724548) (lf 1597573)) (node (lf 96218610196615) (lf 11677368366) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436383241) (lf 1004392886252634124) (lf 5436383241) (lf 5436383241)) (node (lf 7852564549) (lf 7674584201973245181964) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624369291) (lf 3490145) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 123159932829786) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 1004406082002976804) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 6789203541226405904404) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981046450943836164) (lf 14362894422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558581) (lf 1135009369000722484) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206549) (lf 1004410481660166204) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130805) (lf 8707745998485074772004) (lf 16712130805) (lf 16712130805))) (node (node (lf 8117414157133615939724) (lf 1135043458626453624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 1117012562409111628) (lf 139100906021021) (lf 139100906021021)) (node (lf 51132995575837) (lf 6567779555349635563528) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105591) (lf 129755660517446) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 9003002015344788996178) (lf 2483134469)) (node (lf 1333096278779019300) (lf 15033172020) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1053962173196812426) (lf 936825694683004940) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023655) (lf 114358605185036) (lf 2023655) (lf 2023655))) (node (node (lf 85771571798148) (lf 3342709) (lf 85771571798148) (lf 85771571798148)) (node (lf 837769598262853778) (lf 1134992876326256668) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123159329751184) (lf 1062940778773078054) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880275) (lf 9002893894868871446548) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 102265520603188) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 1135023662652096564) (lf 136352328261814) (lf 136352328261814)) (node (lf 999917328870719638) (lf 990899676537126980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 107763280150566) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826977) (lf 927820693310439440) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 1117005965339525198) (lf 1581121) (lf 1581121)) (node (lf 1135030266232520916) (lf 8707628889501600137224) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067569) (lf 7305739413381651562546) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 4764803079) (lf 4764803079)) (node (lf 7181131819) (lf 138550948364346) (lf 7181131819) (lf 7181131819)) (node (lf 59928820162573) (lf 12819005460) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 8707745985290935238668) (lf 1925227) (lf 1925227))) (node (node (lf 10035389081661512728588) (lf 3383707) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 33538930286613) (lf 8265096193911231774748) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929188018558074372242) (lf 13288333382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676543674628493180980) (lf 7674611236765148987428) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550627467) (lf 954865386523361338) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393243) (lf 105560633081920) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398278219) (lf 1004418179181199434) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 8707709972986590625834) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6509830161) (lf 9298086833846011674640) (lf 6509830161) (lf 6509830161)) (node (lf 614467) (lf 122609103093823) (lf 614467) (lf 614467)) (node (lf 6510321745) (lf 9002812823478508863496) (lf 6510321745) (lf 6510321745)) (node (lf 3187075) (lf 9002857885863061717048) (lf 3187075) (lf 3187075)))) (node (node (node (lf 756683911430455428) (lf 3342675) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4093943821) (lf 16643981388) (lf 4093943821) (lf 4093943821)) (node (lf 131405532717199) (lf 945860935041040404) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194637) (lf 7231862348601457147924) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8265105207707556298792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820693) (lf 1004410480989077554) (lf 6241820693) (lf 6241820693)) (node (lf 8121147447) (lf 7674647265562168016932) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186381) (lf 123158389325900) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 1008919572671742028) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 5460866824533992112136) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345131228) (lf 129754720993336) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (node (lf 5302181895) (lf 1004410478170505224) (lf 5302181895) (lf 5302181895)) (node (lf 1876163) (lf 9002920909869565952008) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 7748542341442337062972) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 9003002007648207601732) (lf 1597575)) (node (lf 100617059360903) (lf 11677564974) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081294923) (lf 12818939916) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007269) (lf 6789167508031340363788) (lf 2007269) (lf 2007269))) (node (node (lf 1140957189) (lf 3342691) (lf 1140957189) (lf 1140957189)) (node (lf 1071961176664260774) (lf 138553498501216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 1004411579561197604) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171728) (lf 7748434233061047418900) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10182981059645553156100) (lf 1335408) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524816023607) (lf 1135012667535654964) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653364884) (lf 936852082962071612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956283577) (lf 9002902910864219226148) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270359) (lf 105562780467216) (lf 270359) (lf 270359)) (node (lf 1135012671898730652) (lf 1135030259721961548) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105180088500219139439820828) (lf 7305649318299359805448) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056439) (lf 134153975529546) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 102266795671606) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 990896930777956364) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 6936804511016068513804) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723143) (lf 3424633) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 9297996768450533867548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102157552558725185994768402) (lf 1004413778987139114) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 8117513229723985657876) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870385950048390) (lf 113262784528436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 1135030259721961524) (lf 1531963) (lf 1531963)) (node (lf 6510272597) (lf 1098986069003329604) (lf 6510272597) (lf 6510272597)) (node (lf 16846119099) (lf 8707691956389057855526) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826971) (lf 7822257235954015617040) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601568) (lf 9150548947436481200212) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135028616763703452) (lf 103363220307976) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034785) (lf 8117414167024857743410) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 129205167022219) (lf 117660629778496) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468941) (lf 1004400583371014164) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846266603) (lf 8117477196528920117260) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 3506559) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864341) (lf 8265123215508996046876) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820755) (lf 13959422032) (lf 6241820755) (lf 6241820755)) (node (lf 139104664576213) (lf 101166076067876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18143888187405) (lf 954868685058244672) (lf 18143888187405) (lf 18143888187405)) (node (lf 7010609527555859234970) (lf 927847083871420480) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 1062960569982378058) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 8707800044979138199594) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15100813469) (lf 9298113855443775946768) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 1004384089891045384) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 8707691939896383438856) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293443) (lf 9002893914660080746552) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92368641532038) (lf 3342681) (lf 92368641532038) (lf 92368641532038)) (node (lf 1351112876378849292) (lf 123159127523406) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 8781650092566125265038) (lf 990873288258060308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906717924) (lf 7305676346494193844244) (lf 15906717924) (lf 15906717924))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 7822239238048180518958) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045637) (lf 1062954527366152242) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 6936804524210208047140) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638229) (lf 954876383787122766) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362575925) (lf 963886874261880908) (lf 4362575925) (lf 4362575925)) (node (lf 51133398294605) (lf 6936606350433440595976) (lf 51133398294605) (lf 51133398294605)) (node (lf 9335178535360133824700) (lf 114361826410556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1026913085091496068) (lf 11274715176) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023109831) (lf 909801897895477256) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 6051198665889813790732) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 9002947960054632546364) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3375401) (lf 8707755023276515573828) (lf 155653)) (node (lf 56628540153895) (lf 116559507521576) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035945575395639430) (lf 1062924286098661384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 6272631652368769122316) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3244381) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 14227996756) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 1004393987374891044) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 107762072190996) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 864791188308672564) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206611) (lf 1004411580903374904) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 8117414159328276348964) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386137229) (lf 1008922875703066708) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 981902372551442508) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767885) (lf 6567707497755597504520) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007735) (lf 108864805060676) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597587) (lf 3424565) (lf 8707809069770579001418) (lf 1597587)) (node (lf 8486322024707295297670) (lf 12214255668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 860290892316508172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676901) (lf 8707628891700623392780) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 3457393) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284441139) (lf 7084306414808068325404) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 1004418176631062564) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 9002839851673342902292) (lf 7852679251) (lf 7852679251))) (node (node (lf 116558702747794) (lf 89620667072540) (lf 116558702747794) (lf 116558702747794)) (node (lf 11511308765289750364200) (lf 7516815412) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 5839151175) (lf 891820484734795844) (lf 5839151175) (lf 5839151175)) (node (lf 8389615707) (lf 8707809048879858073636) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 136349106503696) (lf 188431) (lf 188431)) (node (lf 516155) (lf 954876378217087054) (lf 516155) (lf 516155)) (node (lf 139103053766869) (lf 9002749773083725561864) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 120960372670546) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 12416524453) (lf 123157516910646) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688525) (lf 1098983321835044876) (lf 51132458688525) (lf 51132458688525)) (node (lf 16711983273) (lf 7305757406889440149516) (lf 16711983273) (lf 16711983273))) (node (node (lf 13892722831) (lf 3375485) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834789) (lf 954848888547278876) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361361107) (lf 12819300408) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306044981) (lf 6936723459416915230756) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 6107389979) (lf 123156241842228) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 864793388137316410) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 991319) (lf 1004417079401119814) (lf 991319) (lf 991319)) (node (lf 68727329235005) (lf 114360618450986) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826959) (lf 981863889644388368) (lf 1826959) (lf 1826959)) (node (lf 1153027620231151800) (lf 1117010363386036310) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778327) (lf 120955406614536) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 8707800049377184710706) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 138551351017536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967755) (lf 1004410478975811604) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 9002956940865608237068) (lf 16846250187) (lf 16846250187))) (node (node (lf 114909770817673) (lf 927831143100301328) (lf 114909770817673) (lf 114909770817673)) (node (lf 93091568025198314593337380) (lf 963862685005807656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045651) (lf 14967079004) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513108) (lf 120957285662756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85835946946058649289785356) (lf 107215269527616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 1008911877164236864) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 1062963868517261392) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 134152364916786) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 319523) (lf 1008885488885170192) (lf 319523) (lf 319523)) (node (lf 125358554259650) (lf 9127583752) (lf 125358554259650) (lf 125358554259650)) (node (lf 942181) (lf 7305793433487435923464) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 7674728343549600366652) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 8707773037675025088580) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 11275206696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 663623) (lf 860268902083624972) (lf 663623) (lf 663623)) (node (lf 7852630117) (lf 7231862344203410636812) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 14362214486) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465169) (lf 860288694903832612) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 120956211920916) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 864793387331960884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319253) (lf 1098983324787834936) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 7453367401470543560740) (lf 2039929) (lf 2039929))) (node (node (lf 6936696433977169445004) (lf 123156241973344) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 1135024762163740748) (lf 8389107741) (lf 8389107741)) (node (lf 53332555702301) (lf 6125057697579801018376) (lf 53332555702301) (lf 53332555702301)) (node (lf 909407) (lf 129755526299716) (lf 909407) (lf 909407)))) (node (node (node (lf 1409359877) (lf 3473719) (lf 9002956978249003581520) (lf 1409359877)) (node (lf 31338833174537) (lf 14227767348) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173398212802) (lf 909832137485139980) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455))) (node (node (lf 79174300680324) (lf 3178869) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816619585683) (lf 864776894657495068) (lf 102816619585683) (lf 102816619585683)) (node (lf 123159329751184) (lf 1099000915631702052) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846332147) (lf 7748515297854340235284) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 95668450787374) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 981901273039798324) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116164759) (lf 936856481008582724) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599019) (lf 9003074047650059616292) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319063) (lf 756683905725431824) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 9298122896727891165262) (lf 1564859) (lf 1564859)) (node (lf 123709890928797) (lf 6567806576947399835656) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445859000902036996286) (lf 134155183489116) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1004393986301149204) (lf 44535388872717) (lf 44535388872717)) (node (lf 136354878750888) (lf 7453367388276404027404) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 13892706439) (lf 3473789) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 85769423781916) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361344659) (lf 13154902084) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582389332) (lf 6936741473815424745508) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698127515) (lf 138549404860468) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 954868679756578880) (lf 138001394393267) (lf 138001394393267)) (node (lf 991329) (lf 936859779543466058) (lf 991329) (lf 991329)) (node (lf 114852675792889672121417788) (lf 7305739408983605051434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362346525) (lf 7896134284241535614992) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 1117015860944175200) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 7231925392399170682888) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 7231970454783723536440) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2751602697) (lf 3227987) (lf 2751602697) (lf 2751602697)) (node (lf 4093992973) (lf 14630469708) (lf 4093992973) (lf 4093992973)) (node (lf 131405666967695) (lf 1004413777510744084) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 6567779561946705330196) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155233932) (lf 89619862257680) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772796967) (lf 9298023796645367906344) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158293) (lf 1004403883919212594) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 6936777502612443775012) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86322065875085) (lf 116561319460940) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 954876376337989708) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029609626) (lf 1099000918718709842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 114361557975096) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368227) (lf 105563585773596) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1004406080123928584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 7674737322161552801800) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 9002893916859104002108) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 8707809066472044118084) (lf 1138823)) (node (lf 127005338443943) (lf 100067235512366) (lf 127005338443943) (lf 127005338443943)) (node (lf 565257) (lf 747674510333100044) (lf 565257) (lf 565257)) (node (lf 7852564517) (lf 7748371178268217606156) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 138553095848026) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223437) (lf 882795693293994020) (lf 6510223437) (lf 6510223437)) (node (lf 1076488969238724782) (lf 6936777493816350752788) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10182981059645553156114) (lf 14631329882) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 31339772813353) (lf 105558217064500) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 1004411581171810364) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554745) (lf 9002893903664964468772) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117414155484147122316) (lf 85771570872336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 1135026961187029068) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718556701) (lf 6789140484234552836104) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 114362765934666) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 9003074072938827055186) (lf 4630618117)) (node (lf 1333096278779002888) (lf 917556) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 44535388921925) (lf 1004417075508805644) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892551) (lf 120955675049996) (lf 1892551) (lf 1892551))) (node (node (lf 3154255887) (lf 3252619) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322978) (lf 7084387479601361141788) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15034097808) (lf 1099000915765919782) (lf 15034097808) (lf 15034097808)) (node (lf 16577880243) (lf 9002902902068126203924) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 105564055535668) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 1008923970718318644) (lf 136351858475176) (lf 136351858475176)) (node (lf 1108007568553951382) (lf 1062957271447494724) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 114360350015526) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269911) (lf 954842291477315600) (lf 1269911) (lf 1269911)) (node (lf 35738222010401) (lf 1135020364117442638) (lf 35738222010401) (lf 35738222010401)) (node (lf 1008927827197329564) (lf 9002776794681489833992) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067553) (lf 7748461271151486107698) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 12885524544) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625468997) (lf 9932890132) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 8707754992490189996044) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389081661512728584) (lf 3408255) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325524332597) (lf 954848890426392604) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929206032956583854226) (lf 13557555274) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187076642734132) (lf 7748398213060121411620) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14698373275) (lf 105564055633984) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 1135012667535753280) (lf 102816351084699) (lf 102816351084699)) (node (lf 104575551798932480008470554) (lf 990902981514461258) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245789) (lf 8707746001783609655338) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6510092321) (lf 7896161305839299887120) (lf 6510092321) (lf 6510092321)) (node (lf 680003) (lf 630578720997998600) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 6936804508817045258248) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3219847) (lf 7305793459875714990136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79174032212100) (lf 3211609) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315365925) (lf 16912449612) (lf 7315365925) (lf 7315365925)) (node (lf 8781650092566125297862) (lf 945837291984273428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 7305649324896429572116) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 13087653934) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1134999473396514856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433477) (lf 1004411580500721714) (lf 7852433477) (lf 7852433477)) (node (lf 7986896951) (lf 7748434241857140441124) (lf 7986896951) (lf 7986896951))) (node (node (lf 121506572230797) (lf 10939662412) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124061) (lf 113257214492748) (lf 4094124061) (lf 4094124061)) (node (lf 53332555817037) (lf 6051162634893771505672) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872513900345131196) (lf 134152767569976) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3557105701) (lf 123155772080156) (lf 3557105701) (lf 3557105701)) (node (lf 6912925767) (lf 891817738707189768) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 8707800026287440527368) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 8117477222917199183932) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 9003074065242245660740) (lf 1204363)) (node (lf 6715398561535624495238) (lf 116559910174766) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385855918146) (lf 9396019212) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1876165) (lf 6936741460621285212172) (lf 1876165) (lf 1876165))) (node (node (lf 1946296333) (lf 3285391) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260750) (lf 16643981424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395921) (lf 909817291058266148) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577380161132323242064) (lf 9002812830075578630164) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 117108525670547) (lf 1597552) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542185) (lf 113254932774964) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098995421161226388) (lf 1004418178241675324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114361) (lf 8117477209723059650596) (lf 16712114361) (lf 16712114361))) (node (node (lf 270351) (lf 9664299024) (lf 270351) (lf 270351)) (node (lf 1135012671898730652) (lf 136347495825484) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105181121531399715726983196) (lf 7453223270889304653832) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056431) (lf 115462680232016) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 105565330604086) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458688581) (lf 990868890211549196) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781959) (lf 7305739392490930634764) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301985295) (lf 3449251) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286643) (lf 864776895462899740) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438002440724053245970) (lf 936842187357421610) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 8707854076080038838292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 116559171977268) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 837769591349788726) (lf 33539064487979) (lf 33539064487979)) (node (lf 712789) (lf 1099000917779185732) (lf 712789) (lf 712789)) (node (lf 9298289549712696230074) (lf 101166478721066) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237135) (lf 7822284257551779889168) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705568800) (lf 8265123246295321624660) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135030266232471708) (lf 107761266884616) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034753) (lf 9002857882564526833714) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 837765199679471754) (lf 119859653066816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 860288693830090772) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 8707773006888699510796) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 10939924496) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661720085) (lf 1008892085954936860) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933445) (lf 14094426194) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028069) (lf 103365099356196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 33537050976269) (lf 954870336271843392) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 8043735284817523802176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 1062972121162809418) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067049149) (lf 9002956957358282653738) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12953329809) (lf 963849492611383312) (lf 12953329809) (lf 12953329809)) (node (lf 1728707) (lf 860277697908342792) (lf 1728707) (lf 1728707)) (node (lf 1013431976714698912) (lf 7231970428395444469768) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326211) (lf 7674737348549831868472) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92368641532036) (lf 3359067) (lf 92368641532036) (lf 92368641532036)) (node (lf 1351139265865924644) (lf 136353267253326) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 8781650092016033906830) (lf 1062954525352886292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16913375466) (lf 7748398204264028389396) (lf 16913375466) (lf 16913375466))) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 7822257252446690033710) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 1062972119552196658) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 7674674287159932289060) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506840682645) (lf 1008919577168183374) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977629) (lf 981901273039798348) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294557) (lf 8707493781512778776584) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872510601273245884) (lf 115461338054716) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125355399856260) (lf 100066832859176) (lf 125355399856260) (lf 125355399856260)) (node (lf 118211393151111) (lf 936823495659749384) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 8707854098070271393852) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155655) (lf 3424553) (lf 9002902928456405270596) (lf 155655)) (node (lf 30239724199943) (lf 117659019165736) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 1098983321566609416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 90169349013516) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3277149) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 136353669906516) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523155985) (lf 12819136548) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 111060607123476) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 1335372) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 927841584031383604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330785941) (lf 909828286174543928) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 8707709969688055742500) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 116561319690324) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 1008923970718318668) (lf 4094074909) (lf 4094074909)) (node (lf 68725987057749) (lf 6936642379230459625480) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 111063828348996) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 8707854105766852788298) (lf 7158066364012550996100)) (node (lf 1384489) (lf 12885426228) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 882782499154460684) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547845) (lf 97865930522636) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 9297915703657241051164) (lf 63225878470707) (lf 63225878470707)) (node (lf 62128917192721) (lf 990882084351082532) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 7231970434992514236436) (lf 7852679219) (lf 7852679219))) (node (node (lf 116558232961156) (lf 878307490923020316) (lf 116558232961156) (lf 116558232961156)) (node (lf 11511308769138242388008) (lf 138546787221556) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 65426781003847) (lf 1004411581708681284) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 9002956954059747770404) (lf 8389615675) (lf 8389615675))) (node (node (lf 778255) (lf 7600761199080276983824) (lf 778255) (lf 778255)) (node (lf 516151) (lf 9298113889528636407886) (lf 516151) (lf 516151)) (node (lf 121510733455517) (lf 91268592222216) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 129756465823826) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 12214730806) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710733) (lf 1099000914021089292) (lf 59928551710733) (lf 59928551710733)) (node (lf 16644882660) (lf 7674692288364302270476) (lf 16644882660) (lf 16644882660))) (node (node (lf 11745222795) (lf 3391869) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 963856087936237596) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605361377491) (lf 14966784056) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 8707610890496253411364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537361555) (lf 123158389325876) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 7822284280641524072506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794709) (lf 990900776048754758) (lf 794709) (lf 794709)) (node (lf 114852675792889672658419804) (lf 120957688315946) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627507527822) (lf 1008885487811264528) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 1135024762163953750) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 778319) (lf 129751499767816) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 9002947954557074407474) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 13356032135) (lf 13356032135)) (node (lf 4093992997) (lf 13825065036) (lf 4093992997) (lf 4093992997)) (node (lf 114912858300559) (lf 891794096455729172) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 8707854071681992327180) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 954852740864573456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93091568025198314593337364) (lf 1008898681950601256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995624981) (lf 15839256684) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 129753378816036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127537679366701088780) (lf 1116999922857476160) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026805) (lf 9150593972437638709312) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675210) (lf 1062972121565462608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 103366441533496) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 352291) (lf 95667980976156) (lf 352291) (lf 352291)) (node (lf 116561454579844) (lf 14966390792) (lf 116561454579844) (lf 116561454579844)) (node (lf 942183) (lf 7674728314962298044424) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 7748515319844572790844) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 8117504248913009967172) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 136350717116456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581641) (lf 666609717040283660) (lf 581641) (lf 581641)) (node (lf 7315693637) (lf 7305649320498383061004) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 136353804124246) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192783) (lf 828752497765449764) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 129752305074196) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 102259682132020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 1099000916973879352) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131065) (lf 7674728330355460833316) (lf 8121131065) (lf 8121131065))) (node (node (lf 8117288054694580748428) (lf 1117015865977405536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 1008926169741606988) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057693) (lf 6272631650169745866760) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 134153572876356) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 8707854109065387671632) (lf 2483101701)) (node (lf 31338833158153) (lf 14362001460) (lf 31338833158153) (lf 31338833158153)) (node (lf 981897982089117834) (lf 909804096918732812) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 6912794663) (lf 108861046964236) (lf 6912794663) (lf 6912794663))) (node (node (lf 85771571798154) (lf 3277173) (lf 85771571798154) (lf 85771571798154)) (node (lf 133603213631667) (lf 954848888547082268) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027440272) (lf 12819152934) (lf 14027440272) (lf 14027440272)) (node (lf 16443662547) (lf 8117450179329202356244) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 95668450983982) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184553) (lf 1008922871206674484) (lf 136902151184553) (lf 136902151184553)) (node (lf 135804116066455) (lf 1004417079266902084) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 93469628776486) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319055) (lf 819734300642934800) (lf 1319055) (lf 1319055)) (node (lf 1564855) (lf 981897975981359182) (lf 1564855) (lf 1564855)) (node (lf 139103322218653) (lf 6936741458422261956616) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 134156257230956) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 3959808043) (lf 12482871354) (lf 3959808043) (lf 3959808043)) (node (lf 59929625501773) (lf 860280997248581652) (lf 59929625501773) (lf 59929625501773)) (node (lf 16644882600) (lf 7674728317161321299980) (lf 16644882600) (lf 16644882600))) (node (node (lf 13892968591) (lf 3506557) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 7822347314543632957468) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929206034056162730178) (lf 13154115652) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582258228) (lf 7231889378995314442276) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12550627475) (lf 138551552344116) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 963875879145537600) (lf 103916399583387) (lf 103916399583387)) (node (lf 1549304248956272724) (lf 1004417079669555274) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852565098911132447113276) (lf 7674674290458467172394) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509830173) (lf 8265069165716397735952) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 1135030259722092640) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 7305712368694143107080) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 7305757431078695960632) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 92918464454791) (lf 3277139) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315365931) (lf 15033172044) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717255) (lf 936853735786283028) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 6789140490831622602772) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936836693155233928) (lf 13087506460) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93694038668630720082395158) (lf 981877083783921704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820741) (lf 1004406082942500914) (lf 6241820741) (lf 6241820741)) (node (lf 1135043461982748884) (lf 7231925407792333471780) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 103914386186389) (lf 119859854393420) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124085) (lf 963883575726948428) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956382669815962) (lf 1062970465587028060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 115461069619256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1400995) (lf 10469605404) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 882810539452432392) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 8707754990291166740488) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 7453376421863937851452) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 9002956971651933814852) (lf 1204359)) (node (lf 100616656707719) (lf 102266258800686) (lf 100616656707719) (lf 100616656707719)) (node (lf 663561) (lf 860280996711710732) (lf 663561) (lf 663561)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3260771) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 15033303136) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965261) (lf 1004410480049553444) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323242064) (lf 7231925398996240449556) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10182981059645083369476) (lf 15033720928) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136309) (lf 954868679756480564) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653364932) (lf 909830485197799484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130745) (lf 7674737337554715590692) (lf 16712130745) (lf 16712130745))) (node (node (lf 8117414157133615890572) (lf 92368640737296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105565801365660) (lf 123152819290188) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725718491165) (lf 6936714436824497684488) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105567) (lf 120959835799626) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 16643981364) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132727140427) (lf 945860934504169484) (lf 51132727140427) (lf 51132727140427)) (node (lf 1892519) (lf 129751768203276) (lf 1892519) (lf 1892519))) (node (node (lf 5301739535) (lf 3375481) (lf 5301739535) (lf 5301739535)) (node (lf 1089971177395601554) (lf 837755297698627612) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728595) (lf 12819185706) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 8117477200926966628372) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 107215269134388) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780456) (lf 1008926169741606964) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1108007568553853078) (lf 1062972120760156228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 129753513033766) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269903) (lf 1008885487811067920) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601592) (lf 8265105231896812109908) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9298167940976811344028) (lf 97865662087176) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067521) (lf 9002839868166017318962) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 113262583201856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 14966489108) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 9002902897670079692812) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389081661512712200) (lf 3441023) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339638464533) (lf 8043744272225569259548) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929206034056095482002) (lf 13556768842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 8707628904894762926116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8043618171440365453450) (lf 107215269232704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 7822347334334842257472) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 990902975072010314) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 8707755008982864412714) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10805813393) (lf 8265096187314162008080) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 860268901815189512) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 7231952413996934955016) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260675) (lf 7674728341350577111096) (lf 3260675) (lf 3260675)))) (node (node (node (lf 756683911430455428) (lf 3277145) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315169293) (lf 116562057658446) (lf 7315169293) (lf 7315169293)) (node (lf 8191291231262545068174) (lf 1004418175557320724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371817700) (lf 9002749779680795328532) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5570207763) (lf 1335348) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 819750793317351470) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704818709) (lf 936846585403932722) (lf 5704818709) (lf 5704818709)) (node (lf 7986798647) (lf 8117369123332002562084) (lf 7986798647) (lf 7986798647))) (node (node (lf 121508719730843) (lf 13087146060) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107771) (lf 1117005965339246668) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057755) (lf 6272523563778688778248) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345000124) (lf 107764756545596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414891845003001860) (lf 10469900316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151012359) (lf 891787499385962504) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925351) (lf 9003001974662858768392) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 8707773033276978577468) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3309875) (lf 8707773038774536716358) (lf 1335435)) (node (lf 8486322024707362447522) (lf 123156980039726) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99739700883462732043010058) (lf 860285394758287372) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876133) (lf 7231889365801174908940) (lf 1876133) (lf 1876133))) (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 16912449648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418129) (lf 1004413778584485924) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657395039200723024) (lf 6936804515414115024916) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 117108525670533) (lf 16644333688) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023605) (lf 116553870311476) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002017000365523092) (lf 990895278490615868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018041) (lf 8707773020082839044132) (lf 17249018041) (lf 17249018041))) (node (node (lf 778273) (lf 116557896908816) (lf 778273) (lf 778273)) (node (lf 138551150198940) (lf 7896161339924160348238) (lf 138551150198940) (lf 138551150198940)) (node (lf 123709890978005) (lf 7674584199774221926408) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 120960238452816) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 12416524455) (lf 12214435894) (lf 12416524455) (lf 12416524455)) (node (lf 59928551710789) (lf 1062954524816015372) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 7674674273965792755724) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 3473785) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 7822284264148849655836) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438020455122562727954) (lf 990885382885965866) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 9003074038853966594068) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 116561319460916) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232299) (lf 7822257256844736544822) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120885333) (lf 909835982755938374) (lf 8120885333) (lf 8120885333)) (node (lf 2072701) (lf 103365502009386) (lf 2072701) (lf 2072701))) (node (node (lf 1564823) (lf 927820693310636048) (lf 1564823) (lf 1564823)) (node (lf 106115557171361) (lf 1008922872280514644) (lf 106115557171361) (lf 106115557171361)) (node (lf 1826911) (lf 108860778528776) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 7305793456577180106802) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 123158187999296) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929465358) (lf 1004403881905946644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 8117504218126684389388) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417976457) (lf 13087408144) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524299813) (lf 819747494782468136) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852433491) (lf 14093639762) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028053) (lf 107763145932836) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 51129237020685) (lf 963877535526600768) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 8265096213702441074752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139083) (lf 1099000918181838922) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719085) (lf 101167015591986) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100813457) (lf 9150548910053085855760) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 738665112055087112) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 7305757404690416893960) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 9002956965054864048184) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 1351139265865924620) (lf 117661971955796) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1712209) (lf 1062930883168428052) (lf 1712209) (lf 1712209)) (node (lf 138554371817700) (lf 97866467393556) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12013707411) (lf 12483584058) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 8265006131814288850990) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045589) (lf 1099000916571226162) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 8707691955289546227748) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914654638221) (lf 113260637323342) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 1008922871206674508) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605901) (lf 6051198663690790535176) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056891) (lf 120958896275516) (lf 1056891) (lf 1056891))) (node (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 1004417075240370184) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990891) (lf 7305577262904345001996) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 9003002003250161090620) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 7674755369545411149892) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 119858042454056) (lf 56628540203047) (lf 56628540203047)) (node (lf 581701) (lf 1098953083654496264) (lf 581701) (lf 581701)) (node (lf 1597603) (lf 6789140486433576091660) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3293533) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 138552693194836) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223439) (lf 14966620196) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 114359142055956) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 1597516) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 954863182198259764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 945860937456959544) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 9002857874867945439268) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730837) (lf 1117009268907638868) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107765) (lf 117655261069388) (lf 8389107765) (lf 8389107765)) (node (lf 53332555767837) (lf 8707529810309797806088) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 114362363281476) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1089541) (lf 3408183) (lf 9003074068540780544074) (lf 1089541)) (node (lf 31338833174565) (lf 622644) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416439435) (lf 1004410478438940684) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443547813) (lf 101164465455116) (lf 16443547813) (lf 16443547813))) (node (node (lf 702640716170477700) (lf 3506545) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 8264925057125391384604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573265) (lf 1062939679261450276) (lf 123709085573265) (lf 123709085573265)) (node (lf 7718199347) (lf 9002857866071852417044) (lf 7718199347) (lf 7718199347))) (node (node (lf 954848892909928580) (lf 107212853313564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 1008919572671742004) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164807) (lf 909834883244310596) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 8707854084876131860516) (lf 8255135803) (lf 8255135803))) (node (node (lf 86441664369572614215221262) (lf 7822122127965194256400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516143) (lf 963883577471844430) (lf 516143) (lf 516143)) (node (lf 139103053766813) (lf 8707610875103090622472) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 134154512400466) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 136351656640566) (lf 12416524425) (lf 12416524425)) (node (lf 51132727140421) (lf 738671709124853780) (lf 51132727140421) (lf 51132727140421)) (node (lf 136354878750888) (lf 7748479264659274694668) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 13892706443) (lf 3416479) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 981870486714155036) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410953375891) (lf 12819333180) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329300533) (lf 93469494558756) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537361547) (lf 10939662388) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 9298023806540972556346) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120967253) (lf 1062958370959122502) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658419772) (lf 129753781469226) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1318945) (lf 79172354015248) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151776) (lf 9298276023513268551766) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843423) (lf 134149546344456) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 9002956961756329164850) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2885984269) (lf 14227767372) (lf 2885984269) (lf 2885984269)) (node (lf 131405666967751) (lf 1004411578487455764) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674566190327676371080) (lf 954870333050617872) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93091568025198314593222676) (lf 92366493351976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 16376127604) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863572) (lf 134151425392676) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85837127663781805736280084) (lf 1135014321366990912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575931) (lf 9298167925027583557696) (lf 4362575931) (lf 4362575931)) (node (lf 8191345281055680184474) (lf 990907373118521426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 107764488110136) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 417827) (lf 10469408796) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 860288693024784392) (lf 125357547602052) (lf 125357547602052)) (node (lf 942187) (lf 8707745983091911983112) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 8117450201319434911804) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 8707800059272789360708) (lf 1335429)) (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (node (lf 663621) (lf 738667311078342668) (lf 663621) (lf 663621)) (node (lf 7315693605) (lf 7453223273088327909388) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3473761) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 138552827412566) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412305) (lf 1004403882979688484) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 14362632278) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 954865381221548084) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 882808887433527356) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515448) (lf 8117450188125295378468) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117414157133615939732) (lf 138551552344176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 119854284357708) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556749) (lf 90169080578056) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105595) (lf 114362497499206) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 9003002014245277368400) (lf 1409392645)) (node (lf 10920724715757726105608) (lf 14630469684) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1053955576127045770) (lf 1004413776973873164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958119) (lf 111060070252556) (lf 1958119) (lf 1958119))) (node (node (lf 85771370446980) (lf 3309941) (lf 85771370446980) (lf 85771370446980)) (node (lf 133603213598867) (lf 1008892084880834588) (lf 133603213598867) (lf 133603213598867)) (node (lf 123159329751184) (lf 990883183862710310) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662515) (lf 8707745989688981749780) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 95668451278894) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 116555749425204) (lf 105565532897448) (lf 105565532897448)) (node (lf 1108007568553951430) (lf 945863680263340100) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 101166210285606) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564833) (lf 79169937899536) (lf 1564833) (lf 1564833)) (node (lf 1564847) (lf 1008919573745631310) (lf 1564847) (lf 1564847)) (node (lf 139103053717661) (lf 7305676339897124077576) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067577) (lf 6936804531906789441586) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 3959775243) (lf 116560715481146) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 765693306889125908) (lf 51132727140365) (lf 51132727140365)) (node (lf 16644866216) (lf 8117450174931155845132) (lf 16644866216) (lf 16644866216))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286629) (lf 8043735265026314502172) (lf 33538930286629) (lf 33538930286629)) (node (lf 8043744303020015894674) (lf 14966882372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434528969722038816768052) (lf 7305676355290286866468) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14698111123) (lf 878307492936286266) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 1008911876090331200) (lf 138001394393259) (lf 138001394393259)) (node (lf 1794139) (lf 945866978798223434) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 8707691958588081111082) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346513) (lf 9150512881256066826256) (lf 4362346513) (lf 4362346513)) (node (lf 581699) (lf 1135043453861691504) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 8707664918298619166728) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8707709980683172020280) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454789) (lf 3293523) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315218445) (lf 917580) (lf 7315218445) (lf 7315218445)) (node (lf 113813078204559) (lf 936830092729516052) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 6936714443421567451156) (lf 8389533805) (lf 8389533805))) (node (node (lf 936836693155217544) (lf 11275624488) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407855654) (lf 92366493548584) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852499029) (lf 882810542271004722) (lf 7852499029) (lf 7852499029)) (node (lf 2023543) (lf 7305712384087305895972) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230805) (lf 123156241842252) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504349) (lf 981897974504865868) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 1099008066416705644) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 120958627840056) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1466531) (lf 116558702215196) (lf 1466531) (lf 1466531)) (node (lf 5839118407) (lf 882780300131205128) (lf 5839118407) (lf 5839118407)) (node (lf 1990885) (lf 9002902895471056437256) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 7674755365147364638780) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 8707854102468317904964) (lf 1335431)) (node (lf 127005875314855) (lf 105564793733166) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 765688908842614796) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 93467883945996) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 3309923) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 136354475212896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436448785) (lf 891802892548751396) (lf 5436448785) (lf 5436448785)) (node (lf 1657395039200723052) (lf 7305712375291212873748) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83418980840616371454885892) (lf 15033983072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558569) (lf 1008911876090232884) (lf 35737953558569) (lf 35737953558569)) (node (lf 990909030104334484) (lf 1004413780195098684) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249018101) (lf 8707755005684329529380) (lf 17249018101) (lf 17249018101))) (node (node (lf 270363) (lf 9664102416) (lf 270363) (lf 270363)) (node (lf 138551351550138) (lf 1117015860944044108) (lf 138551351550138) (lf 138551351550138)) (node (lf 105181121531399715726983244) (lf 7231862342004387381256) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105535) (lf 129755928952906) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 16912449588) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162635) (lf 945832893937762316) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911047) (lf 134149814779916) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723147) (lf 3408249) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376418857106) (lf 7822257242551085383708) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438020456222141603906) (lf 882798991828877354) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 8707773011286746021908) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 13086851124) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261800) (lf 123152819290164) (lf 136352328261800) (lf 136352328261800)) (node (lf 9076798001593970114710) (lf 1098986074036666436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 134151559610406) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564827) (lf 79172353818640) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 963886876006727764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520860) (lf 101164197019656) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 7674692309255023198258) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 116561118134336) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551661581) (lf 860285395295158292) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 7674755338759085572108) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 3473791) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 8265105201110486532124) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 14966931530) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 97867541135396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1286173) (lf 927848738507571264) (lf 1286173) (lf 1286173)) (node (lf 138001260044443) (lf 8265069192104676802624) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 1062960575552520266) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 9002902914162754109482) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12953329821) (lf 954842293356625936) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 666607518017028104) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 7305739390291907379208) (lf 123709890896033) (lf 123709890896033)) (node (lf 3285391) (lf 7748515317645549535288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92368171745412) (lf 3293529) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315365901) (lf 117661569302606) (lf 7315365901) (lf 7315365901)) (node (lf 8781650092566125297806) (lf 990896931314827284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554371817700) (lf 93468420816916) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5570453523) (lf 1597492) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 954858784151732270) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852433429) (lf 1004418177570586674) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 9002812838871671652388) (lf 16712130803) (lf 16712130803))) (node (node (lf 88521223348365) (lf 138551552344140) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 1135020364117164108) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555816989) (lf 76974940848136) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513899808129212) (lf 111063291478076) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125355601207458) (lf 136349911810076) (lf 125355601207458) (lf 125355601207458)) (node (lf 98531217821735768159698950) (lf 1004411577682149384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 9003074032256896827400) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 8707800054874742849596) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597579) (lf 3326259) (lf 8117504252211544850506) (lf 1597579)) (node (lf 8486285992611741450374) (lf 136351119769646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291179273090748661770) (lf 1004400582834143244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443613413) (lf 7305676342096147333132) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167521805) (lf 3408241) (lf 5167521805) (lf 5167521805)) (node (lf 8781505959233624260750) (lf 138555109113976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096337) (lf 936838888822538276) (lf 7584096337) (lf 7584096337)) (node (lf 1657395039200706640) (lf 7231952420594004721684) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 85771907383428) (lf 16644595832) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119913) (lf 119852807847988) (lf 66524279119913) (lf 66524279119913)) (node (lf 1098999269653250196) (lf 1099000917242314812) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410315284664) (lf 8707800041680603316260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 221207) (lf 117657408552976) (lf 221207) (lf 221207)) (node (lf 138551351550108) (lf 8043735292514105196622) (lf 138551351550108) (lf 138551351550108)) (node (lf 139103322218715) (lf 8117306057544056471560) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 129756331606096) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 116560447045686) (lf 11342766217) (lf 11342766217)) (node (lf 42336231399437) (lf 1062926485121916940) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 8707691942095406694412) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956871) (lf 3187075) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 9298023790048298139676) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410953392339) (lf 12819251250) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 6272640672762163413028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 119857706909748) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 7822284278442500816950) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794711) (lf 1004413780866187334) (lf 794711) (lf 794711)) (node (lf 68727329366109) (lf 107763548586026) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826967) (lf 954842291477512208) (lf 1826967) (lf 1826967)) (node (lf 141300197728441) (lf 9150593983432754987092) (lf 141300197728441) (lf 141300197728441)) (node (lf 794719) (lf 114358336749576) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 9002893911361545863218) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 12885819456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929432590) (lf 1004406080929234964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 8707800028486463782924) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 89619861766160) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299797) (lf 837761893560385576) (lf 64325524299797) (lf 64325524299797)) (node (lf 5704933397) (lf 14966997074) (lf 5704933397) (lf 5704933397)) (node (lf 136905641205973) (lf 108862657576996) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 51131384569877) (lf 981891934036115520) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 9150539929242110165056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 945870277333106768) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 114361155321906) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15101075617) (lf 9298122862643030704144) (lf 15101075617) (lf 15101075617)) (node (lf 5704884293) (lf 1004392885984198664) (lf 5704884293) (lf 5704884293)) (node (lf 9445746397716005126304) (lf 8707709954294892953608) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457297) (lf 7305793462074738245692) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3490139) (lf 5033271307) (lf 5033271307)) (node (lf 11068532865973654683660) (lf 119860995244116) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 5436465229) (lf 1098983322371915796) (lf 5436465229) (lf 5436465229)) (node (lf 16913375460) (lf 101165002326036) (lf 16913375460) (lf 16913375460))) (node (node (lf 14161191059) (lf 13087752250) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 8265123225404600696878) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 1004406083345154104) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 9002839860469435924516) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506840682637) (lf 981901277938794580) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362575901) (lf 116555749425228) (lf 4362575901) (lf 4362575901)) (node (lf 51133398229021) (lf 6272559592575707807752) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 129754989428796) (lf 1056879) (lf 1056879))) (node (node (lf 30239724216359) (lf 11274911784) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583311200390) (lf 945860934235734024) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925315) (lf 7748299120674179547148) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 9003074060844199149628) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p29315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2012414c8bb1051214e3678853115d200e8708802a313075c1e351878fd222ba8c2c62107d5460e3d5829503894606032863f080945fe06480c5004945f600885f110b145ee2d485dca1c7126487151799d163df40ad8e32a2ef137427b84f31d5545d639685a70ee913461ed84d0a2e707a431a90ed001208828b8c1cb06d204f40b3516f8e5e0d6a29ec5470a7a2a2245cc8bb117145b631a8646a24b18a4892516b8f221e643b844d18d7213428b4c3db07aa146a8b3cf8d1d1e13a47d344d1821213428b2c3d90cce18228b1c5f9003208821aec3ab06b9458601f805900e1201e41e8806a2bf01341f5515d81fe134a8adc059044145662e485cb0999455e31e86390f550a9e0f382a6a2ab09dc702515387b603fc26851518e5e0d728a7c7c7078945361ed84d090db07ac31a821c902721b4409435f87560d7a8a5c3ab0e5e0d7a8a4c1490321451e333809304c145162d684b2a2871ebc3608748853b0ebc14e51418752075c1e041fb83d2189c0fd513f9c2e38a41368e34a27b0a6489dc68f0d1618221e4c7cd079144e689c913b1c9e10f4732513ba27244ec21d8e50a277110489cce5b1cb2114c7255137889e112c21c9008a26b415451a8a2306322892899c3ab0d561abc1b05131888610fc80b512f806644b2895c1e9225544b630683e090a7222442947e991121fa2895c04503f544a61e6845502ba423c853912790aa1fae41e87eaa24b013442c473b8bea17dc39d505b8c7e416a891c10f02cd448630b863521b911de2e384a7018611da88fc3a90f9a077c1e2511d8f8e1dda88dc575140d446625287bd0d0a445e4479115914a228c34e51138f9a077c1e351118d0a0e9c059828aa21f1ec4391866d0afa1d2c34d910d918a231c44f510b818203aa884c393220f1f1c1e351058d0a19bc34d51038b7e1ef425285d2a203076c1e350ff90361f9287ed0dd0f861eaa87dc3d70b9a172c20250d983ba43622f0c7cd0bc143e638a871d0f552e6627b8114903722fc40d40ef8cde19c45cc40e981de06b407441f983d201240fc45e18b8e077c2f050f78186039a87ad0f50c26183c80d50f59e22182c7894f319dba08a479850f38c121b5433a50f182121352178c3a505e143be29c8a66a1db187442c50b7874242da875c3d700be033420250e98c3a011442c50e7811210b2872c5cb0cfe00940a281c4a1c7129424689bca1c3234440947ef911a231c3f750df90da218a86ec72b0e52182286dc1db21b3030407650d79dc23ccc1148dbe8163197c34940ad815a002c058421f83d6087a86ac089085d416e0f5905aa1a73e7c868c43d1f25431e1d487cb06520f22810d021201e431c8035021a04210fc21e8e5ea043408422b8e56a19f0ea41e450cd8c321c6c32350cb83420342864c13f0aa9431e222843d1c9941be2e680cd20dd43160448430a187430c80784551cbd430e22984591c99430672e902d08ae403285fc6170cb619e285ec5bf03a642dc2e990bb908e22464498890a173076c07650b783a60eea85ac3a503fe1a1414681a305e542ce3938143068542c62e385ab0bb942be2e483ab0e721eaa1f3c04b07cd42b6024851ea1571b743ba50a98d72042415a41958182076c0724193832606a40ca50a7859a13fc0798116a14b010c08f50a381fa42860218183023d427e3b7867aa13b1cfc27e86d0a1370d340e2509982fa037405350978e821b4284ac707026e0c2242dc85b117e2132849c013001601ca848c01f00160f9a847c611006e13fc1f0508d8d6e1ce415b508b89d603d408b50898e0e04dc299508787a61a8c07a84bca10b1fec3f3c89b0fcd420e38887170f55420602383e6a0ff06b40d5829d0f420c2a094c72d0ad1048e30e81f680f704a4006812280f301ec0048078a0fb171c2f0507787b241da83dc635047a0bec0308220a0f341d408f50778cce024c217507581f603e40e25073903622fc455507187aa18841f3506f8d2211da836c3af05351dee2e6869108f51de63bc878f0ef5411e0f79046a0d7173423b50698f1a1a74467886d91a2227242bc8bf10b51f463e8885690b307a40fc43e987aa0fa23ebc7d710d91f4e3e98858a0cf18a483043e98c4a0fa2832c3d50c360f9a1f4c51307d10a5e1d78296a0c70f541f34801917e2002830c1e903f5417e44787df914a1f7a33fc131026a009233dc67f0bda19ea097c133025e00921e3c3a9078d4176396814b0ad1416e0328220a0b30e340eb83c687730e841dc505781fa0ad2376c06d00de0092373c6ed0bde1b9a82ad05320aa0c5451d505594c2414e18e8311148d414670b82751e8d413e7028ee504de3b1a826c2751c6d412e2a38539151941261b68b44a08f03f435782b4a087051c0a58430a07f06b40da81909f6b3ed481f90431e0e0af47dd4fb59f6a0b4c15d82cf1ded410682082d3059e3b9a822c7970f1e05241ae504385820b5c775496d887615444b6503fa07e3ed67da82c705ba3ba27daceff05863ed2820ced905ba3dca81fcef91f5e0b2c7e849cd939a40f624a849f09122dc24e6c9cd172a12844e349cd8926125c23f89cca077017403081c4a073011c1f54eb98086049a6fcc4db09da3ae26b8d0391ae200a40168df89ae340e46be80311ae140e6015802f006a35ca81bc27704da385a81ac26d04e63b1a1dbc1d3076d) (ReplayFast.packedGroup 6 0x1f143978776a3ff1f142ee51fd887e3e2a8fdc6ff0f5547e635987aaa3ef1a1c14551f583ae45228f9c04920c147c63328262a3df1cdc1af51ed8e5a167c3bb51eb81661a1485e51e987061ed41dc51e78b1a1ecc25d51e58f360d7a8f1c7250689478632e825ca3bf18941f551dd8f6a0ee43a588ad108146063e681d90bbe06248c051db908a228c34c50c98f7a432488151d9808e0f928e3c7bf238d475e14b829d0d16098242ac7ff10a947562cf85dca3a71c9c20c8554a3a316343ef47ef8e7215b23efc1cd094a026c88187ef111e06843ef80d0a39f15b42b584bf0b75467e341919ea39b003415a51cb808602a28d5c3b9235603428e4c733029a0abc1b051c7a35e47168c1869aa27b19b43d88595027e1c8c20c874b227a15528e1c0c301d9388613a8e208fe305a43f880d09e5b09a479651c1a19212ea865d0cb02d146fe31a821ea37b18841f151bb83b216b42ef51b98c4607da8dbc14b0ad546d6341845ca36718fc201513d907a23323f7c1cd0fdd21e63f5887891a31c944688685049a22748708833227a0a2a34fc1530e7215aa34cc69f0efe1a628d8c1cd097546be0e591ad8f7e0ee28d5c7e1108d46a6060906ca34f16b48aa51a58f820ee28d1c03f10b11fbe88187ef02d146863e083b9217742ec25d519f816a11728cecf89089638ca8cdc03b233302240575197889238aa8c1c849115145ee0ee85dca2ef02843388280a2cf077483e515583b2177289ec1a1068944c68608074a25f1a44836428d8d0e0a32896d17722cd44a630d83e2a243034c3f1869c8fe31f7c3f851058fae2142879d10d0e9543263a5888d915a22321e4c3a90791430e02490eca183015402b81c48fb31f643ed50bd81a21a6c3f1c7e3115101c60098070a1571c8c43f50a7807e43b284ecedd0c223b9a84cc0c5052d41fe451869a9733042435c82b691b30ebc8c148d78c3e43ca14dc1eb053523561d7913c91a700ac5cc48d18f624412463c60b21390e861d090bc918b430c86048c18b8e45ea45fc445226122ee22b912e916709cc8aa48a583d64482449c3cd2259222601b912890ff1704864484b835e41fa2e9c03b2131108e01b90a687771f0c85543a787420eea145c3a7051509560f2825487a30f4421144bb8b7e174a179c3a505e508360f1820c8417078c105428d874e0a32143c3a7050d107e1e8841e85df0e9417742ed874a0bb21a0c3a306810a261d3828883eb07840fa42a983ce0aa21dbc3a1076d0ed61d083b487c30f341f043f787a612ea1e7c3cf07ed12de1e984b689730f4c25c45538b82154a2aac5c10aa911762e2845c9093212c42447e390961f8a3f9c8930fe521964498864907b224c43f47e191261f82003c83d000d1ffe41e87fe903f20f440f47d991121f62443c889110d21de444887690df222443748a3914a228a40cc8a51031203e452880e904722ec41148ad918e231243ec8c710f920d646388349043231c410480b918e202a44ac8d11129069e46881a690f7234443d486391a2218a419c8d11065209646888249137226c45648859136221243ac89b10e920c644d8830910722cc441485f9166217a439c8c110e520be460882e8f9f22fc3e74867917e219a3c6c8d70f19233e469878c913323643c6489791aa1e3244ac8cf0f1917a644a85e88feb22642f447db912e17a20d3c7f5034d001e3ed80068fb31f6400347d58faa001a3e7c7cf000d4616025850f07d50cfe1d1833e86870e8c1a1434587460d1222fc5c508bd10761e8841c88430f44210441b87a2106a25ec3d3097937e627a8df8a2df0f548c25161875645ba094c5c9025108de11b9160a29f0ea48a743c983be0f228adc1eb22b540e61ea9038a2bf0f548af516583da45928a8c3ab22a145761ed915ca207074488150b78f8242da8c0c1db2215439e1ec90e6a1e31ae487850c587b24312847c3cd211d42c60ec90b0a11b07bc84650b3874642ca091c1e9024543561ec90d487cf0f541f3508187aa420282ec5a720b90a661d78298853f0ebc14f41f783d207da23dc5cd08f5096e0f6825a84bf07b412f425d83da09722b2c5c90ac90f961ea83e487d70f541f543e387aa0f8a216c3d9085910ae1ec842aa0af07bc82b44758b9a11d2239c5cd08e511e62e68478860f0eb4183430b875a0c2a186c3ad061913361ed84cc86c30eac1b0435b87560d6a1acc3ab06b108860f58220843b07ac10e422383d6088a130c1ed04c10ac60f782b0856b07bc15a44d587b61352267c3db099d086e0f5821a88070f5c20145378b9614da29ac5cb0a6914ce2e58532860b0eb41824309875a0c2282cc3ab20b10ae60f782b8856707bc15942b783de0ada131c1ed04c510161eb840488030f5c20043fd87ae0ff21ffc3d707fd10be1ec842e88630f6421844d387b6134a297c5cb0a5d14c62e5853087870ea41e143c587520f121e0c3a9078117762e385dc8adb17242b645698b9215a22b3c5c90acd15ae2e4856aa0870f6482145db8b8e176a2ecc5c70bb1177e2e385dea2c70f5c8c0515987b645628a3c1ed228d181e3039162a213075c88450898b964222854c1ef215142561d69094a32b011c832507b83d641ea1f4c04b07d1464e30c86e4a32303cc15390ff022d0a6e10d82210c720a6a8c7c0ff024d463630c8647231717dc37248059176)) (q (ReplayFast.packedGroup 6 0x44ac60c4bd585422f5430a861319dd2f565ea8c05183131c600980aa98db00ec98e4c43801a30d600d80a8980b0eac1d682b117e7003400d80aa97ab332c01c9327262621b45ea830f044e30d4638933318fe2fcc27386a303ea1fec44d8c04986b21b45ea8227199600e416a81f50ff6226c61a932d0d5e339a61ac4ff265a1a84602c6cf0e164d2a5ffc76f0cf92f566658039264e4c4c9a78bd5186a302c9a6933318852f5601c931317aa31b4602934d08262ffa602d33308263012636cbd500724c4c1d583ad18da341c9a692ff1a1531b69899333048e146c636534d85c24d340fa4c6d89ea280a5eac41317aa037c2078c6ca6a3185c322534f844a0eb41d4832f19854d3627580f526574c1c3fe509789d61a8c84b532787560eb49274a138632284a690c551084132b61348cb498b71ab48a64bf385ae0b8462d4bed8a260492436ccad26562fcc1d683af10da08fc9938d21081a2fb25f9c3ad075e21b411f93270826101c5f9534b875a0ea489a532387560eb41d7825d2646096a9a4c5f50ce94d1e0c38120a59f187c3b486e295bb4b3c56e53458cea4d0e2fe86e4a683002400a8124a67f0eac1d683af1a6f0acc15885f7002a088a677c3ab075a34dc97f8ceea67b0eac1d7933b8cce024c131532b8c364caa99bd33714d14ce63e787f703e94cde538854114d94cd62fa842ea65732b49959062a6670eac1d692fea663184c16581f4a65f148c546532d87560eb4159532b875a0ebc004863504454ca63cf81b70a0e14342b45327875a0ebc992c63f00ca088a991c5f50026088a990c65b21894c7e30d83e6a63b01cc98dc01301514c6630d9184a62f016c20153158ede06241cd531387560eb408486b905714c4632d8674a61f186c96b530d87560ebc1d48a4b049a285a985c3ab075e4bb2984c3ab075e4782982c6a501e64c14153881d260f1fa408a530586324c0e08a91870d9d4c060c18394a5ff1abc15952fd8c4644aa588c36916214bee02481faa5f3061403d52f78036049297ac3ad07520cc2979c4d722514bc630c86e89d73061475c52ef8d5a1da4375436b95562aa41b58ab0a5db021c12d52eb81ea4ba63099085806a045484281f4a5cf18cc20152e58d4e03dc1fb52e381fe0492970ca2f0aea28da96fc7970f4a1c7a96ec6cf25b7226c3fd52d98e7a055c1cc52d78082418a96ac6a50d9d4b4e3b58396a5a31ab48ae52cf93f20c5c51252cd875a0ea419752cb807e189c42c48958d0a1a6a1d1c3a30e4a2252964c7bf2357073c8d552c783da07ac14c51f98d6e47e2962c6f105460c5417752c38e4a1d2a960c09d039205a295fc62521014af636c86e122754aee34284a30d394ae632e8674a56f06cc2b652b5912220f425d81970aa94ace0a987390ad14ac63e186dd0e3d4abe3e4871ea55b02f405f8024a55716ac954c7c922a9490e0ef9242a54f1c1418652a5895a41f2951c1db253b0cb494e52a1853a475c3c99058a53f20a441b529d8f96433a94dc67f0a694a6604380aea52f389c13a8ed881df03bc5e6867317294a5654b92938a862a22948c54b0a8a2a12947c54b13ed4a3629f8a04a51719bc3a75289826e14da812c54b0a7e2a32804d139117e402422b90248207041c08181c4a50f49fc942c67115394a0e25f852ea50311ec254527f8ce619bc537527d8f26433a93dc009002602ba93cc1d90b56176a93bc3ab02920712915c14906bd2f2e12f868924552e5e5e58b96a4eb1a440668478972f11f48dd8b96a4e7099c64251a59db638a41338f3c973709341b38727028646941a2883510812e5e5cd849f172d49c6043926e979711f48dd8bcaa4df197412f428b8d0a0d9c126827d1012203c87088450516066c8d64bcb892612545e5526d84be022c04380eaa40f0e44903526b83a646923bfc24d06ce09f4404880f21c22114145877f077149a60a49150a4cf026c702523b827e15ec89152158e4e48ea327c1c90f62027490a464d8c9a17ac32750cb83921f843f990caa0bf417c06852178f7a074490b5257897e14ca0a7d257029e0ac2027c04f041949263489248a4cb0a5c0dd830ca4af42a492b82b2a4c71f342ee52618cca098292fc19f06894976391874aa4b702b433d8e34a4b30b2c6e352578d6e15a292ac03d00e5494e15190b2a4a30a8c1a1524f81fa0ac2926c1370a6947062c292388f671ecc8e0524b87b60f642b35249819a0a7291dc24d222248ec1a25247a0de451c8975245802a047a921c7cd0bbd49063c787930ad606d4835523f864e433c91ec7910f2648da91dc835102948e633784a50f66440c864888f0f0a41fa91ac20f05320a5c3d09234a46f083c14e923583760c2a919c4bf211144be066912ea2df011c8b75231807a4304012522f836a03b2916c04107c948ae333906aa343074c8d0522981fa0492869d0d31f0d489e2f685fd0dd1489631381f6a44743b40fb800b0bda097a910c03f243f188c830521d877205a43f98846a43702d406852198c2e19e290bc683016a42f290ac66d23d546ee3e291ba843308641558024a427224425d52118c3a192a8d3c7c5234d483e0a281470dd9483605290e4a3c704f48f1520b828a051c01251e386ee478a3f1c1db220d035603586990fc60352904c06b2241481e0a4914aa40b051408d818ea4071e443cc8776a403) (ReplayFast.packedGroup 6 0xbc07a83d309d2044445d486f8a7e28c2434c04d20cd207e313912a900f172c2e483f48feb0d1c1ca47db88aa0f82361d1870da117a686790548bcf02ec8fb45cf8b9629f2088d1270221153e23883a6899f1ef42529117220511c688a884488b703fc26a43f78b9617241fb44218d5a45621fbc0ff099d0fd61ed90f087e70b840fa43f18c4647ca104c5c90b9a196c21541e580b60ffa0f0c73902a60d7a020cdfb1d0a10fc741402780ca46ca003c209008201340258d7d084244a40f083f105b2364c16f8d9518462f6c5ef861b001a002c25a8519000e366c21784310abe16942ae85a3004e30f433e8da0804f0ac41cc82f905ee0ef41df81c508e21eaa003c041009a012c6be83f105b2364c16f8d95184603d4351861b004e003400483d300fe0fd4438886b0fae207c42f8bff1b42182c329841f000e078c0f28d8b1b1a0bd497782b0800f116c00383f30bd10fd60268041009635f41f882df1b2a03d4351861b001a37c42fb931d17fe36821f8c04d0082012c6be80f50d46135c0138afb07e10fce31583f526290fc61fb8df10a4618cc6cc420984ea0fcc0138209084244a426b83f104e20b840f086a30c360104005854f0c2622bc368873d0cfa36cc9698dde8a9f135c98343f3804e0824210912907e2078430d80410096002c13a82670c26135c13882e10d4612d428c9307103a22bc368873d07e619f41548db3067209821f9cdc91b9e4a246d5420b80a6082a1f8c04100963602104c1e10016012c02080f501ee08246c142558bee1912104c27104ce36149698d7e83c30104026804b03c203d410441e18082013402581e1041335f413a8d8704ce19746bf41e1a25210842fa86a309ae009c0f082cd04122bec6f8420984ea01041338dc5008219746d441e184aa0824309804d008230740f086510d46135c1e988710fea0fdc1f980090bea148420180411bda19741338dae84ab009c10484d705c22be2104c04d008230740f08b0d0bea194435184d7004e003400483d31b42366c6c8865d00fe36346f8887110d221ac43787eb100e001c439885f243a36546908d9f0bce0fc43ed82091b260b6408a42098bfa194415b82b506720bd412a82091b150fc63b784d707e2153c08a81110d86055c2a685cf0b6d0fc62fa865107a2116c20083f11b31348603f84431a4137c626b8041009a00242f383f683c307840f28da10cba363260ec26f004e182c60e85fd0082013400682751b1a364462b8d94961b2c34020865b0cce36ce13a8cf984ce36c2586c04d0082199c32d8b0c8bcf148429185e69847308c16582cd1af9308e6c182e11b212c366118da08bcf100c6cc4421808201346d1842104ea37da210c041084237c40268da32252135c005865b0862153c2f38867161a37441388db28bcf44a40058041084237c40268da30096362407a861b004e4cb43f2865b09ae045c0ad815d1bc22ffc6fa44218082012c6c4804d1b4644a426b861b004e4cac6fb9339084112f687c864a8843108467c8df4884301fc07a815d0886154408b87e510ae219c21085e709794d3633a85f50cb2195c87c9350a673002c020804d1b46012c6c4932d8592374416d8db39b663782995c041009a09d46d14db384ea099c6fb8db30cba4b4a993c63308014c761668d91187a0ada98ac4011b314bbe19c83471b220b3415452d3868e0982944c76f2571487616f815b2115425e2a88b7a9a17197433c4cf984ce33e432e8db29a0f196c2174cf984e219f43b78de0995b199c2184c7f8b62052c2dd4c7b8b6216ec63bc14b0ad9315e1a382b6989b0e4415b441f80fe194c20f4c3d868e308e1378d8c983b0b7c84b815b115e1fa48454c1585ea0882605c4a70801107e222841e967b0bd415a4afb90e22be63f58114879b1c1c94442a58bda17ac2308401002610ba103c01b015d08162ab915c80fb321403e820518ae331a102cd0b184501f660c8c8500fa081498e851f07560ea498a420599ca4c2c656407d80fa332a100c6130d4a07d4153881b0fed01f61038c8517aa080460584f517aa30741028c1501e60b2430a8039079a21b41d583ad075e2c1c5878af7054a07fc0fa87f70ffe01f2129c43d1879081607982c909ea21b41d583ad075e2c1c587820515ed080610084ed040213d463b92ef09e631fa101c1cb243908066268cbf167a314463d8201167a339a100c0f30c2a00e41e6886d03c60eac1d786a504a607d457c8201040607fc57d824f04a21f62129c0f326550816129820498f70b2c1648c7e967b0eac1d48d07167a09a41cb876b18f52cf6040886d075e09a467c82c901e62be457b82058c2a00e41e681e303fe081499c4af987560eb41d78b3d049a2be267cc3ab07524b4c67c4d079a0e4c741348d56a63b0eac1d492d29a0f09a4672876b1a0d2c3607b8b0ca5df0eac1d481890eda0e62586c6a70979081e1038cc68f9f1da430f86ea840f32145868d0a80fb21b40f183ab075e081c10287f50f9e194403e82629a1709941398c15261230f2586cc8517aa2c346654d078c3e4c4262bc265189b4c2c65a4b0d87562c346838c5705862c3c19d8c4c9a0f0eac1d482db161e0d9c58a4b0d961a13d462b4b0d961a13d46264cef8c3e4bba626d30b18992c36161833b07560f7c5864c058bca0a9a5eacbd5190a0eac1d682b30bde))) (q (q (ReplayFast.packedGroup 6 0x4400f80aea853077c94e542789864dd209ac5330a5e04d4200542587b60f5c297542383de0f6c35c8608a47f0c9c91f884b841e212aa10c0090026507e0b980aea83b00ec03b541b83da07ac9cf54198d5a1ba2a0bc76d0dcd0ede0e9837b076d50562a48a969d6714d4759852ea827022c12f54118ada06cc29b540f8d7e1b04515540d8d9228d2a05c58f0d921d3aa04c54b14e1501e2a58a1ea80b100402f80e4a807169c8db53cf826e0c32446c38511194ec69d891d6911b1b044464c2398464f3aa00c1a90ad142ee8d3867a9d6704c426943b78b1642ec1db48b7915a22da739ceb31ce515ae2cf856aa7ff4edc0e253c9a7922a529fec54b14c14fee01c83e0a7f341d409c4b5789122d5a9fbc7a90f4e1e84186835303894fd62539166a7e704140e253f1841e0cc26f5c4071bd518b631683cea7df10f444953ed82a6053426953eb826e0c2a9f4c03903e94f9e00a8072a7cb26dc2458b28a7971e6c3c9900387221dda105c62d041537b608293ca9b1336246f684071bcd3626209840d2005308e0f88c231b120b246e8488f911e12ea9f1c7830e1d479e23e907c911b16348f3888d251543ae8b190eb052d4f8620080c9052d4f7e0c4839ea7bb01841104a7d8a86152453e53dba04a2a52739cf191ce60b3477753c1810a4f029ecc08901554f5e5cc830c9e3b3c4470a843f1e394f5612090a6a7a719bc5a94f0d9e1a10542078d969e1b3c342098d9c9e4f054c1b04f0f9e1e3c74788843b1e4d0196032821e96b32d642438b62a77b01849de53d1808e02ba9d8c0c527614f3e6118da2a75b1e6c3c993aca76f06d49db8296a79b054c0a5839ca7970d2415b53c98a962a6a949c69109512efe9498bbea78f075425480eca78b002c0098076a787016402b830ca637002498d53c182e2029a61ac04318694efe00493baa77b0bec1104f099e12365c2038d989e1310342098f08a77702140b880aea773019499353b7869a023c8eb53b5869a09829d9c18700f54ec60438296a1330e3c15b507f88c641dc84c48bda0fe22f29d7c1bb01c94eb62d48770a757076c86753a98d2212ba7e1c4af05463f0a61ac183186a047a9d3c18901594e9608184d49e37118c83b4f0f9e363c3c2208f0a9e3710f42298f1aa747016c99353a18b5612c29cfc0c1052d223e83f888ea73b297c519831d15354e6e1488692a73303040ea80eca72f4e5c78584451c154e5e22b843d1c1d4e5604380aaa04f06a40da80e49ccf406c813843f1ccd42663499099085d4e4e08082b4a723037c9c7c03b01552bce0ea818a95df2bbc3398af2a71b016c20042a98d4a03cc154536b83aa0392982c2d9260908660f782188d97182c365420185960802945c7b12515485e24892168c9f127432748d186ea23429b0c62f26d5412e08293608a7b14f4825505f83a2417a0b4c57702d14bbe01a92ee87a700cc1e947db80661f6a8e9c14323a547461c591d0a30346048894cef8a0633ba9b3c13326cd4e2e1bf91ae9aff16446bf51e9839647a28f3c1cd23cd23063e288c0876f1f041db52d18a164b4282ec5c920b94e260d481b501d54e1e023919890e713ac43953858aae10c29c1d1d704b54e060249346a49b1c1c926537f8c5e18c43d553778b4a4dda9bec6f105e14dee30e8248a6f3021c041906ca6ef12fc9bac14b0ad14dce0ec85daa6e317e42f88644a6df018c1ff536d836606ac0c6536b8cae185c30453698c6e10024e2c05f0389128625089c509162dc2250c4a1090e26f24f1c9e30942127c24989c693c74da44f1849513894da6251849717294d9e10a830aa00b075405f81c49d67401416582c91d65401674b82e11f813ef680282cb1f794d9612290a6a6c721b41148be0a6c306e40db935fa3f20ada488c5cd01860712487c90f122218227f9c1cb039e264a7f3cfe708a610f47f94fe79fce11047f0535d93d6295c0878a24a097412c54b42e585460b929adc6670126169c21853598d1218229abc79b20d5417e05984a520be440a1d0c7c107414d5633787b10d354d4e05a84910d06117a931c1df24c54d3e0438260a6931e4c3cd8770a673075c1e24169827e07340b4532d86322a5a439c03505c221ca995c2e1059a322256bc5cb0b92162c2bb8b8295ab171c2e585c9158a2b542b98ad6a63b1ab426a53158d5e1b92977c2d503e94b4e5d18bbd091e275a944c24100ed367e2e585cd1b3d48761c88774a3ef189481c51b3890e2cda8d1c0f509be04528c3d2db03e9461636e839ea2bf00d408a51598476456a88bc5fd0bde19f284bc08704bd33ae67582bd059e33b2675ccff058633aa270c4e10876425a88aca310a8228b2878c2f50565422e31090808c5318a48954bb989ba2ee2210c50308411b2e39f86caa0cf1a8c3674df58036047a6f8c0fd023d34b62548d2c9b6718a48af4daf89523532088c1870b8e172428881109b57197413043f78a0a0fda6cfcc8322c632623e7c6af0a221f3a6cdc76d0dd5364e01e823b1b17016403b4d858b96173465991631a91360e2e585c908b535fe2e385c90af6161c5c64d218d5e315e07e82b6987b15445354c1d8ed64ae2586c24123452be63578c56917700fc83048738d461b0c84547d58fae1f52255c0e5095521c61e383368b6b17ac9a444e98c4246121e9c43f07c104463b685b4805f) (ReplayFast.packedGroup 6 0x73c1dc54ef8f6e1a7245bc8b70e8d53b635684cca9d73e1c7ce84fb1d0d53a612486350c894126824837906ce2c3a824d0491629539e29d8986a8c717dca3154e5a7363e247d584ff1d15538e24892c880bf100c02f906a80eb016c03a54db80960f92a69c6630855509e32c8676a8071a0c244869ca7af16bc3bc48cf919e42528e2c137249a422403293d682331f2483e41138f7e47141da40038232000c08953eb8c66192225ec6170bea196425e455588321a0c3d8866d0afa1c8c34a88a7107a21942aa81a108b905860ae81611d014d3618b8a4290e7184c4394b9b83a62e6a710c6611c41463e0c2918e8c1b19ac306456b8e5a15aa983c731284d49a63969402a4131c1c9f540658c7e0192828c39124d1413e07a9306a07b185c9a6502189464822805c46726d13d661908a849ea33dc47b384571c4d38268108e090892114421b8e4a9e9b27fc538832114a53b2613a8ec89df707742ef4e3d9c7a3d341338efa9e3f003400a80769d9b2e547a84ecb888e10d47c24e5fa09e536c82882671c693876317861b0c9138467088f591cbe099c78f4e0ba9a613cc27a8e8e9c07380c13a826f1d99380e70e82691c152e567018b949c37197c2154e099c1210e4225900a9c1339442198e5a9c0709dc13682731c052e565ca8e0904d2386a5cac2751d9511fe5ca903d08fe121c5b94f39801e005c03b4baf9e722ef25cad03d172a11fe81e849308fe2ebaa70c1b30ad1220e2cb884f9106213a72bc43b1cad537e2bf858b1775537622784551f0d4e6e9cd8e8f09f23a0a9cdc4fd09f63e327acce111eb1460e06080e48c7318e410e4f3995063b4629c8a8a9d8b460c1d3488f8f7a223a710c6392735384670882691c413846708826f1da1369e6d38efd1d8a36826d3cf391d8a089c6d34f399bb208a479c4ec5845a08ac7624f4f9dfa38fc1338f4ea9b7413c13490509d9709bc13b8eca9aeb35d413782751b19536631b84670d2552f68d69183a30652f2a6bce051cd2057477147d98c4250ba029c0530fb153565bf8b7d091a2daa6d2c22d1b49427684e86130c2a3e32368c6a50da1534e7c684f71d05463e0218505231d081e0068206a9a31a8c36854cf9b8a36a66c782691b515336a668415081e36eaa66cdbf08263e1aa65cf9f04d23d0aa64c62f1317185c3244973a04a48bc076891128c525be4b78493093e25ca4b7c96f092a262aa40c689218a5202a63ca090a9628326bacd7504d235ca67ccd7b19f23682819c29128c102c623680b0a02740cc80d84dd202540ce26d84f32065527e0f7949ea9371ae4a4d52eb89d64baaa62c60f03e9183630690f4a9873b8413a8e30a06b40d4a6154b3886e11247c24f3f9e7e09a476e4f419dbe09a47a05035a06a3d1c1328ee49e7b3cf41378f7ea06f09ac81b8f46a8fb52cca3e54c39e7a3dfc1348eda88e31efc23891aea98315dc5bd5489a91227daa3ed47d14b93d467248f5104ce3c125a1c37316850a2e338828aa90f003c00e80ae826b1e8431b813528ad4cb69968a42a82b521c48f5291a522505454043a78f7e0e9aa5fc319147952f63df869aa977228c34b54b98f7e1a5ca5bd1832359510e8b0944322a152d60d581bb01cd52cea3e81cb13e552c6084851aa95f0f6c00883d50046047c28b44c3898616eaa56c65f08c610aa89cd37d033e0d0a804c5a30ee122fe89c9009117e116422a900aa95716848aa54a983561772a53c5a90ee952961b78371157d528e2d091b6a9432064415549f9ff200921dbc7c1076d527662190a4a937042426954998b3e1dc2a4bc99713320c744d1462d80a618b2a4ac03b00e5524e0d485dea923146c28f84bf0b6d523e07f8514a91b2e646908516a917433c0d5830aa8231e6c3d09410a91327ac18c89e8a90f240c18c88faa7e7187c33a4ff98f521e9c08093f29f8b152c5184fb783ba030c25380ea923b24742a589149e433f141618f209e033c047db82cb1ff1521603d810a880b18dc20254838d5e0ad2a40c0c308e9132e26586baa8ff291418c8a5ea8fb074c0e689ea94fb29f4542853b151951ee3308262a8f31864a1854778c3650c2a3ad24d16b151ce00d82b6a8e345ec25454578c6e0ff29d7c1ab275d019e00b80130012085409780669f5f3f4474e82cd1f5d5106362940f150d4a6e5ac9295a84a4a6a55cc36506f60df455c5025835651025dfc53516b3409494a453d8a7a4a445df4b578d5e515a5a4cb5916ae123424c8b48a8df185ca18546d8cbe10baa35c0c3095151a63d487a728cf021404181c4a7ff1ea43d3829105264ffa84dc7a90f4e5154a09909aa8cb04141a482b0a8c7017c200541f810a507aa30c66104bd517e04781c4a8bb1814269545b93e6043c518522f835248baa2cc65f21a9515ea11851aa87f06aca1f54558cc20972a29c05702712c963378671164951462d49262a89f442447654278b4a509aa26c097032949960f681eb03de4992a25c043015d51263178648a88f07ac0f48248a88b07842d951d38bee17f4349487d8b8a474c393887ca887054412f5441837603b2a1fc1bb01d550f60d483c6917b1edc360866d117a1c3aa1dc1b3025150e632b8676a86f07ac0f78306a86b198484b48cf9732422243ec87d119d50ce3178646a86318bc322542f8cae19e2a16c32727554d663469358a857)) (q (ReplayFast.packedGroup 6 0x276e286849693a71f142cf85d893a315a43c785d8939f00ecaa749cb8bfa1baa4e0c1db078126a630c864492d307742ed42558bde0952473d43f0a65239619493388e6b170c562465582a61fbc268873906b913163199316892f18941f1446f88fa301caac89e107f627042ec907d0b3a06b44e584970caa0f8c83587a1256e11ba24bc9cb07f611f44e0907d035e06b40d589e10bb216748b387352ab216f4472849712d625a426248e591ce2394262c9a9139e1e849ac84c50a65273e39887ab20d61bfc212860893970fec4f0847d138217642ce91670b8a272c4e4849716d5272e1fd847d138241f40d589e10bb216742cf91670e6a556460385c51396540c9d183e308dd272e4e58b75093a2ecc35f8bb09397274435f89ce938327044e58bc1274611ba4e5c47d13c20fec39a87912ada167492b81ab0bb5270623e955913c21cd43c8942513520fec3e48644935317dc2fd83f926ad1cd61fd89e12ab2301c2e285c308fa26a439a87930f921f145d48bc717862e2424e866d13ba077423b85db0aae4c442ce8bb91ad11cd623e83fb0b8a170c8b389c107f6278423e85d90b3a459c2e1873513a62de239ac3fb08fa41f40d689e10bb216742cf9559180e0f8c6fa906b0d1219d44e587351a9e349a4e5c5c314d126a61fd89e12ab2301c2e285c308fa31cc4d486bf1396176483e859f035a2eac32a906a9397301c4d486bf18e60fec4f095590b8a170c3e28bab17162f1423b86558caa37d24d4c47d07f627842e285c313522e742ce85db03ba27065d389cb093a2db24d4c3fb13c255642e1847d176e16745d685d926e6176c92081dd262226a44e084a3170d26a624b85c313be276c4d4866d0b2a35b25dbc5c316f212545db4c738e160fec4f08c070b8611f43c985d922ce167c2ce949313a62f1638586bf2ace12745e2465589ae0fac02584ef0caa155c27b84dd18e552d627786549beb13cc27784dd1a62155c6974b77801637d21fdd55907f62f0496b840b082a2fd21fdc63307f65564200938d16ed4d5e9ac847308f210940dd92610c112f06205840f1a450fee5e083fb13c212fcaac83e322094ade3c994492862091c38f4b778012418c237c415081e2fba1fdc3fb178111b60d981bb26ae15b21fdc9e108fa55941fd87a10f3611b495b853287f711f4ab2846f0a5a27840dd906b084e109409883fb07f20f5c4b780252ab206f423e8b7721024b5ca5a89e296ef25bcaac85bd0b7e55c487e867516ee29b2ab8d5590c892dde207957088df11f4ab289e10a661e64237906b08fa5594aac853313c210941eb8b770b7e2452237c1b508de15b2ab2c5310a5e06ec3d08478aa2717042df8a90aa1354243044bad8f8a544a4f0d5652ae627843c987c92ab217142e0847d0c8a18cc23c8b6f092a2eb24f0d56508fa17048b3957513c212544e15575892e128c5c75573aae617142e0849509462dbc06189c2aae717142e08bad171e030c24b89e0aae334cc20a845117de00ec61255658b7e1704ab2556f837614daab6d55907c51fbe0a987ee8ad71f142b5549397122e2c35f8b788ad7167ca49856a9a9f10dc6994735888e139c225843309fe35546168c69231e353a398c7310e6a1822ab5c0c308f155a602583ea9783170c2df8b85092a2f02ab3c9df0d7e27724e9c49713a555965c684951791558e048843096ef18c437f860896eb2ddc35f8b74aac314041f1555f89de34c2aaecd3902ba218444285988cab13dc63c40818b8a1704040865507a1556e2fa8678a51300fc94455598c364412aa3c41b2a8e5532aabc5a126e555561398d0ea333010c8cc555382ae02b269cc5c50b8234e2aa8c4ff05c2000a8aec50522b908162828204aa9b17042df954c896f17042e186a3096d553e0448024a20b103c66648938b82170c27386a3220a224aaa6c73f0b2d441688284b68ca7020c044906a883717142e08653083534e603f841c980f301c2078d38980f4c3c20a8c06aa9705742cc44b98b82170c07a84b8aa931074aa3c8571101551607f8024aa87016c03b55418c420f9a8ccc18323311a9e35382a6aa7f1f1c1e1553da8aa4cec835553b8daa1b6c9ac5539875a1bf43d555378dde1e8417981fd053932b60498cacaa6b14a4488503b801e00740554e95a076088a738ce7105c20b2c74a553380d6265a930c7030a693bb61a792609ce339c41668eecaa5b54b414c540d8bea17b43254ebba3f20aca4c8c4071b79261e73482cd1dad24f649e898913221b144a6493da81a261c360893c9d6f3aec757843b1d6d503635f940c8d631ad435887aaaa63341c83b952f818a41b2a96c0c504c154ae1218122aa5318d411046ab8d561aa43d55527847a45b2a92c71b282d548e31386eaaa431cbc1b0551f839e54761c083b8851b046c08e917e817702ec146551b8df21bdc30455198f0a1d1aa8bc4b3248d545634184910d35471638391c4aa2716a42ec55118f964eaaa87c42708f554363e1877095e70754579950b8ede0632a84c01d0861541e0f98280aa0b14a40318402aa071bec29a44238c22108c35286c2aa0317d42fe84d3002a1002a2bc3fd28ae53fe31d87aaa9fb4dfc32254fba9d21932a7cc635049153de013829d0d22515aa7ac7c90bb94f960f5829e93634f942518489136153ce0e794bca63b147c98e8516a9e3) (ReplayFast.packedGroup 6 0x2a1c541866f0cf63eb205dd2a314061f2c04c824b03b60ea451580bb150e07cc0cc80c1273e431c3f190cf053628fc1c78163002a065c1588ed683334a8c5018a2b01762a1c0f9805313de0e1404c824b03b6286c1268a4f071e452c8b0914f029a0ca415a8a3f0bee17bc0ff821d03ee3b0a05dca832546280c51581f300a627bc1c480990496076c1d4866f2a220c3c1948a3f0332232c4078281012e02ec50d80c1273e065402c829a817707fc05d4199947e0c3c501866f0f6228ac0f9805313de0e240a080990496076c1d492c30e96497452787830e4229fc2e4815306c20a843478a1b03fe0bbc413880b22ee299a05dc6850cde232446188cb100a438440788a3045e02ec140935500d229d404b847d21ed02660ed8099218e066454286e703322a1ca078a2b0342076c02989ef03460f245408a83111a19bc23e8fad1e92197493641a3945606645438371013106860cc8a870132076c91f90c7150a1b9ca07819f940628ac0f98345150d066604c87c7285a076c863864c82c74f548748194825b19c45334099950604b45438a3f00a627bc0b192a31456280c1c2831303e6065c04c87890332286c3f1838f149e04f419f883710722014407823304f201a4a26419983fe0a244018230832f1f1c0ed8a2b0546065c5274099825a2a1c02989ef013204f40cf8a4e813304b454381632546280c51f81db14560c4c02989ef070a0ea40cc8a1b01821f8c1c78a4f067e20dc41482f105de02640fe93b683331a140ff8fb70511058e0ed812d150e1f1c54290cf061e28fc0d08a4f14560a8c02989ef027a0dcc19f883710524df40cc8839101e20ec3f988b90f6e1bc43878a67014219c413f82e102c506860968a87033f1f1c0ed8197871e0f1a0a0c053033e27ba096ca2b147e2a0c0a08a030cde014c4f7838b0f62076c18981f304f62034404880f1016208c41490e11066232c44f91e3149e04b43e5819f0e961e0c3c290b50d36286c23e90db078e014c4f7838b0f6219bc3e5819f24ba29fc2e481db219e01ec50181f30e7a0ea40cb93cd0d1e0d1c9ea8986833f1654533419780a627bc1c5928b0ade16349318a80825b04b4542414180a627bc1c5873d25462a140a0807b14561b9ca0782f31f023a3c7a48a4f05920d1c7b14141950a19bc02989ef071609ec406880f1046232c515812d8cde0e2c39e83150d820b9c373928b1f5a3b9c0ae92fd1c6d0266095812d0b9e0712029d109150e209454281d7253a280c3e590cf061e431c51f9059149e46241b18a2b0546068c50d872503e60ea41a0824b049e09448978a7510320d0c92981a1033e065c09d814114fe1724347899d15061714151890b0f6219bc34188352a2a42f445088a7113a0264411882910ca0e8c17182ed26a61bcc37a86c700a51a3e060939f20da071434793dc903344245438825150a075c94e8a030f96433c18790c7147e4164527918906c628ac15181a314360d04125912f14ea07cc41c880f11462a0c3d8866f0d0654541409355133a025c23e910a868344245438825150a075c94e8a030f96431c51f9059149e46241b18a2b05461c940f983411072203c13d867314cd068e39281ff049a068c1a087891072206414448e5870e48e241ac49d14cd20963859109150e28ac373940f070e209451f82f3149e0e34541866f0cf63ffa412c82522122a1c5158387281e1c2c37387af03ae0f041c68a4f15061c9433787471196228c41a8a03247e286c3428696906b0c7c7b94825a2122a1c515940f0e161b9c1b8c327140607cc1a2ca830cde3b9c8dc8fac85e70dc441242878f9623920d1c3750e4a093414381a103460d1494f82f2902f1ef4909481584b6022ca2f428786ea09343928287102e2054414883524be0bca7dbd4a105dd3cbe11382291b6d36966d28f2e9ea71e6c3d3879326fe43324a9c95512a60092483c907120a0092788ca71063a289a759c44f089a3942353c0f70d4d3ac632d84309c47190432186089c2b4fe40e24e039c2a09947114bb18bf617cc3224a7d88922ec2473c2771c0d041eaab93730b56076483e879111ce29f4a1287970f2646ec2e39365020e50fc70186010c0a431475984772745041ea1285330a6a016c08381c51222035c060867b1cbe54049364e6583da397a701c0d7014605cc860920c820f041ca2e920a9beb07c47388fbf05923ac26a7c5f90be2191a639c6010be619d2603c5ff0be219d25e3c5f50bda19125e2c1ed27c9239e0528fb703b2555c9b985ab20fa1e440528a7d178a00349c685f709a6239a5e2d43f0a6929f60ec811926e616ac53e4bc3a49a01949044bc18dfa0c225dcce031ea63c441338e50976f11849d14bb3875606bc0db83a907e20e5c1ca92fd2a152ec61ee88c50896111c7324bab807e091403b4ba9a0ea2e9e01e81249717073c4d0416182c237ec0af8e2883c718748f9405383c6014a5c4c5cb0b9a11ba5bcc613230e53425bac7b50cde546408948b58c424c42412c31505461bc439287af0d82209445a870e904b2094419913893c3019406693b893bf1d1c3c2869693bb41440a49149031e010c91449d38df614ba36fc6df0dae18224e8c3af0d1e1eaa237c63307f90fee1fd846f08fa44144f089dd13a618942ed85d903521f244e886ad0a0e1b8a4eed10508de0fec4f0859d092d)))) (q (q (q (ReplayFast.packedGroup 6 0x438c4ba48f18be2007c2ff8011289e23b46a788f103120e347d248f18c0617c4008906111f648fc194892111ee23c448f86e5070e1b040f98f069a9f17c42ff86770be20044830801f0bfe45040c4838d04c2397a4bcc9791a9d39462e289089a9f237404d8157003e004405385f10bfe19dc48d8e35130319bc7cc49798ad602a40ab801f0022029c4bc89811ca20ca46a74e51a2fa1f1c30180230032007c2ff85f9056a08844ad91d704c206b472f876f078d260630180230be2007c2ff8011247e0ad4830895b04c219e472f497982ae007c00880a70f8e17c400f85ff002242f41e1483b87aa39441ec8e5b07b620ec4c0841912f142f61c7876f04c225b24aec66f258502a646e856b015244244ae502d8be2007c2ff8011071a060c7d2c2610cee25b68308e5e92bb44742f885ff0cee25744c7896d1f3319c44bb495d87aa0f647cc910512b93e6688e85f10bfe19dc337896d87aa0f641ed8f971f4a3ea44b68f8a92cb180c2f883d507b61b9428a492983ae0e4c8a748bf87aa0f641ed94e51f323eac7d38551130102a62b5801f002202a445f49278f1e0f1a069c7e101a5238600f85ff0f361cbc130906c917f25841ea83d9117e2384493892922fa499c0f9893692bb25744b0c5f10bfe19e24aec8bf12e9238691f88e0928310644a048e18be217fc33c88e092b71f1c1c7943d22a1238630180230be20f5400883d9117e249c04d9061056a24dc7128e050592047c6fd456b91c245dc4ab8963092225544ae84ad12c20f7c2b5895b0f622eb44b3496187aa3e1a2b5c95522ee255c4b18683092202d41ec89612a2a229c43291b5083210ec21f895f217a15ac0e48c07124a1684816496187b243424aec96112ba152c4b2495d8a7e44e44ae51778d220f5c1ec80cd08f545260d981ab031d44e637d9424a23b052c925477b819a1dea822d0452311441600f801101553c769cb8f1c96230e0c1444ab985122ae45884ef79dee0b741734ef79dee39d41638e6a9def0b1416f8ef6a1ef49249b4829ca18f1d8c3ab87aaa16b3f1451a507d83b6431a827c6b109a50d469e683510e7540de1858fff8c761c1c98b4f0b8ae6162c2c18ace9c1f473c2db4d5788ae10fc6ab47b38b1a07343d940318062383c0198f0a806300c401c8e4a9fd7199412f4fd98c761bec98b4e718cca0d3c13146758ea219d26a9c455087e354a363ce710d8d3efe0ee81189f6f195c32c87aa906b20d41e34f498d5a1baa789d13b0c1219748364ec393ea043c5194ebd8dfa4ac2752c18526e52916924946d14893a6e2f693429cc33bb41df87aa948b41dc14c49cb93962912260c4c11beb04c44074b478d5a134a214c0c7085126de36a86db0c11126e59b849b136d295e0ee80ea939728cc1888a5e930f261c75284f31d4d261e27a84f71fd5242e924907691870e245a348b38f2646a244ecfd709ba3f62446c4f509e63af241dc4db1cc120e637e830c906f155c2db48238cba208a41ac1ad053920ae0298a56904b137c82748239b560974045829c885310a483548198ed24fca408c0c10539203e37d8532901b07342bb84ba901319c424c858b111d15562418554900b19749a748038f924fd23a2c745221a1a5a3efc363206e44fa3edc8b31dca09c471a46f58e0e4f3a379cf6305923a3a363cdf51e250bbe28182ee8abb198c2ae84308d1f32b4897842c88cb0234232842c8747168403d43718aba534a1b5c03d1b150d1602c823f00ed0a96152846120c60024005933508010d063129062867f118420042ef8d5a155c26942ed85960b741708e9285cf0b9c16482db1f750b9e75382c31d350b8e107829c8573096c063953c853717b44e5428986d62ae4a528ab28503185c33a427f89f21f6a13dc3ab07524c0213cc55725a109462e591fa849f17dc2f7864a846b135c03d94e484671244a5e42318c3e19e2117c0a1040507fe337888e8347147c9c2851a83431a8c07a9302833f0d2415c41979e763d7419d8f6482c707540c7414f807a551206ac4f109de3a3a05dc1b306b9026605a94e280a72a0c02989ef01762a1406a8a8103be28ac1c2929d140607cc53381df0132267402989ef013602ec54287cb093a45dc40885dd0ade432a06ac099133a014c4f780d514cd02ee5338099133a2a0c02989ef01762a0406ac58b0fbe0e1451540bb950602644ce80bb00a627bc04d81c914ce053c33880d51405053e04c8053015a2a0c3db8099133a02ec02989ef01360724533867123d6286c91f91131c6a19ec3b5807b14561dbc1c78e371bf638cc166857f1c4a053c53f40bb88fa02644ce85e101762a020a0c72f223902ee24d8a66813302ec04c824b03b6014c1d4819701824e7c836807b14561e4c867814114060ccc0b181f305ea39a476b8f5303330b347734141832e076c04c824b018241b43c983c702820e3c52790cf01762a1454187b70d024e7c0fe8a2b247e08ec51f90db258a11f441588a3025a1a6a0a0c1db032e026412580c120da1e4c86783c7017628ac9cf912f150a014c54386e728820e740a0819f1f5608d40cc8ee6832f065c3f1805313de28ac1c2819701762a1437394411f01065e04c8a1b049a293c05d8a85071e2a1c373940f032d0666029807b1d1e28ac13381f3059238dc5018f63040e0c9c85485b9056a1fbc2fe90d4832f) (ReplayFast.packedGroup 6 0xd741b1913d124216a43b6890d024244b2018c1e707960f541ec8917123e244c4848e510f72073409f848108322034018888b10f6069c2a980b7017203dc3ea92e4905b245c33ec547123d0bc61eb94250f420f641ed8531037611ec0d987990ada24e41d2812b0dde44e42b7891711da243448f8913121239443dc85af090210644908723256a20b444c868711e602a418c9536850f0a1c47685ab12190a1e89c885880330bc400c8940803f1f2c8c44019916600644708953121a150c48f89350cfa006400f88ed11ee180c0118907056a0a1c481837d1241241e49b890705ba14444a249358032238447685af12a92386470883d8a762432093c3d707b20f6c81185232039007e41e8949087e253a00cc0190e164dc200cc2f11282253433e8019003e049c1bf8902824f055c30180230022447c47b8127120e0ad419494e6920f24d416d8936803f00644a685a912420e2447b40198cfa008c00c801f002220f44a4894f087e241a4aac90d12a714e448b494f87aa0f5c1ed8fe50a463f7a4a6c91705e224f24a4c3d707b6390c2918e46927b14fc4a0483d87ae0f641ed8fed0a463fc2178c67d124a50941eb83db0a6206ac1ec81b30f3215b40118011107a0bc447085b9024a062a470c5ab11d90bc617888b38046006400f8011120d20f62d488e085e350943c883d707b614c40d586ef079a44e4459812b12720bc4416883d03760f643d0847b03661e642b6856f122624844848419215524e61eb83db079a23ea459c30f1165249689c891f0a96245a470d139121a21662a4891e8cfb0f541ed89250cfa44e442c89390eda238249cc6030be20f541ed86e511c3146c486467d924a2434011801111c219f430185f122d21db438d86e490771c8c3da87488cfb23dc30185f10bfe17e449c890f0c06008c15b834707ae25243b6883b0cfa253449e82671c760b546fe493d9e960b5473c467d8be217fc1ed8523127a253c7098ed304de19f4791494f87b60b546ff82671cf525263018023056e0d1c1ed8949129e148c7318f2504ce3d6a4a7c3d71caa3c641338f5692930f5c4a4894d05ae38ec1338f4a929b0f5c76f49498be217fc1ed8523127a0b5c7098ed304de2ffc791493d87aa0f6c2038fd6927323dc1eb83db128224f449b8511128a0b5c49c494587ae0f6c7e385231f81250630185f10bfe17e4487493d87ae0f6c49a893705aa24e67d885231f6524de1eb83db1de6148c777493587ae0f6c74c85231d2d21660c388588407026c101492589ae008c1ea801107b624949a3912c924b135c30185f11b3523c60dc87aa91c3061c08f483b8a2220ea46cc61527d122fe37e830691670f14a0a48918f964402447cb11157121660118011023d20ee0118011268d1fbe3e583c28f4f08e411046078f321e3c38f43c18f321dca176c1d1094a223a054c0a905da1e9c1e0893501520bb43d383c107b60f6430387ef12be24944b3838922ee255c0118019003e00444b1913d12a5181e17680a90f4e0f044928967071217c400f85ff00220e6483082610cee50ac76643c183b6181c91f88912352216406083af10760f041a688b29077181c060889110760a72459c02303b6006486787910f2a22cc0e246078182224414e80111b16181a448c019002250ac0ca807703b61e4c1e3889127fe1e840118019247e22cea128138912350ac2f89439002225b242cc1db003e17fc1ce826111660f1a3d3c2ed015203042f8801f0bfe00441ec83db12061f8c83088e1071e09844b087a70ada4eec72f47a78fc60e3c00f85ff04c246a43d380c123ae1f1c9d581db075e008c2fc8155038a4ef441dc23b0c0f50ac0ca456b870a448a176c0a905da181c4b389630cde45dc4ab85f10bfe19dc1ec83db10761fbc2b5483b92ce258c3d88683129e0dd44aa848326aa443c44f895f115a44742b7895c8c0f17c42ff867922ee02a4176895712aa258c33883d924d215ae4af895508323e5a176c1d50182180c01185f1003e17fc1ea83db22120bb488e92a10ad60ad4303883b253a098437291a90f2621648c4456b85da447488486030be20f541ed923f20fa1b942b58859a05a147449e88be8ad7030400f92a103aa00642ff85f9078e0f043c98c15235220ec13042ed85da48fc0ea80c10032007c2ff85f9254215ac8d48261071a20ec60a83c08ad707543d087930f4e1e6c9d5918905f605d446c42ed8182180c011801f0bfe17e415a92a1107609848d48793275646248ac8189032902a68bb8603004617c4008856b015223744bc88f105d20ad447682ed12722524248897110b22244453894912721a0c2f8801f0bfe00449aa894d20a216b44b54891892202d42b7889110ca440c8da89450b42250449b497191ba0bb44a49177127212440eb86030be217fc884929d129a1b9433b866f1f3e3eb49d0893c85db180c1748023056a0bb241dc38d20890bb62f8801120c20bb48bb801f0bfe20ec828896b84c212bc33c80ab1a9d20ee17688dd0ade45dc2f885ff0cee007c1ea801107b212bc0558e0912ea25c4472897685db23748bb86030be2007c00885a10b5616b43758c0701560bb44c4896b130a19bc04f883a85db301c1ea83d905da263c4ba86c90ce6399a176c98107aa0f6c80942e785da0b9a478c9790ad623c40544d4f87aa0f647048e1112e2)) (q (ReplayFast.packedGroup 6 0x211445180b8993f3a3c73e82cb1cd131be2048c22938b1864375406380c62712618c7bd2361301e04d91aa97ff024c333825e97f705241c88162978b4c8421886630eed2bc694691a715e12e6e78382cd1dd52e2e065802496af0dfc8d043b789320eda588d27b01c92ae63b686ad27da454253ec4bf24ae168ca1d41f9848607e2002c52f249a1bfc15a40018002001408a49cf8f6219b492e4809839a20224dbc59d0bba06ac92b498f809603fc2848124931b18d40f586190e2e420c35586650c11262631a823f0c91261631b94fe802300447894983802226da0a7c011029d26060088e228dbf004436f497f8022273a4bec0112a111cc60088730851b0044146497b802248324bcc011241525de008951a92eb0044a9d49718022527a4b6c011241d019e008806692d700449ac496780224d824b2c0112579258e00892ac92c3004489d4219802208624afc0112461235600888d4914b0044452495d802243f246bc01111ad256600890e492af004486e412f802204ba33fc0110cfd1bb600886ec804b0044012460980221822347d0770d1e386ca974955a22a28d24a9c0112106199436f419983323b5a4a8c1290731253e700826f1d7d2536a9a932691e744b4479895091e306dc478483983de07ac41c490d8bde24323a7c3810e9d180e277860281731a1405c488f8762223a4a4c3631ded251623e8a7c92831ea47a9493d8e5a4022483d3ff120d1fe60a687f892734d8c642419f820a067a13fc61104fd24de0e98b8a88531a24214493587f631ba498c3fb19b124be1fd8d2a925b0fec5fd492b87f63582494c3fb19e9249e1fd8cba924b0fec64f492187f630c248fc3fb1ac5246e1fd8d4a922f0fec6af491387f63502487c0110506225c8bf490d8bee2d5a484d4812ad5241e330909a92071644a6f48ff86ca529247ed12f21d523ee1ec8ec11db208ac6c748f783d207b447ad4cb1dc1093644b824d126123ce44b897f12b22e6c4c1414382864852476c0c320d523ae70b82651c0917ee2f985fb0c9123a63e291ec90271a143de911110260a1a46ec1ef03d60cac45f489d87f6346244cc1ab0789225e44b81eb03da4e7c46e8897113a226425748dd912e23a4479941b11ba23b424788ea91e7225c96387a124ca23e444b81ef258e1e6c0f681eb052e06d41b088f503de23f41518f5e91db22744be48e991322452471d521072923863da951e91bb226444b889d11c2237447448e19132225c44e84a5092225ea46ec48d11c522ce3c79154834f073c0d3489d819a1a445e24899912e506c96381eb249207b414b81ad0f264a9244bc8970c0217cc33c888a912f24b449786710c0217cc33c887d03de07a4a4381831d1a3b947b082c912551f063e080b52355222e0f48e6490fb07a40f6903510b317cc3008678907b3ff478182cb1f7120be3968774905b1264414c58b2341209e3d8866f0e8d17e61ac81a9124e0d6a0a9c1530bf120860ee88c0902f205c26d84df1d3d205e75084f51fad1d3e3da83b48e9b1d3c3be874c901b0e340f047f985560d823eac635047e456a3dcc35d06b21ede33290968e4f2c9451946ef8112472a34dcb2d094a26ca33ec0d51d15193e33e864f081e37aa343c6871d963e542198f888d0f3e4c7ce843b1f0d19f63278de308163792327c40d082a104c800460389e6137480845ff89de13b426c901482c305848bc437786ee2c622fcc1ef03da1ce41b045f18ada159c39685ba8aa738bc7c284571f2d153e3df854e87b7160c1d043d99e5e36921ebcd7519f10f5641787f8879b1e6c3ba43cb8dfa0c2a178c7990ee908be09f857f06fe08ba172c30f07910b8e7f38ff51fd210ec7fd4287894a1a6a095c5af0a3902a63e393aa80633cec76c82691ee1008e79d8ed904ce389a00cc0c105c5004601183d500220f6c00c812b121a145c086811f07b600641ea80310256243428b913901522592095c287006244e433e40a9806244e41eb83db079a0064301802307aa004409282b50a2a414435e80a9061e24a489a40a9806244e448f828707ae0f6c0188531003250943d083d9037611ec48485c50f32159409586ef079a1ee447d891311ee23fc1d2872705464df441388291042225c172868706ca02a2143c3d707b600c429881ab003250943c885dd122d08ce6fc8ead09be40420d3c683046500c630185f10bfe17e449e8031121d02de26c8eaa8063006401894af107900c600c8031016e469c4b281a6806300649548916803300644a0853f0062245a0f3c817114d00c600c80311281069e2a194e6803300640ab828712490066a158018824f227427984db1fb9048625484b301ef030c23d4019803217c40089060816f150c4c64019803202dc48b40198a7e006205cc7bf0d3902a605488f2816f0064018c543123e1f2441e85ab0b52167460388b3123623b449089130cda049c20c890922ee4fd4479864f11b9006645983d7128250943d083d907b614c40dd847b03661e642b68939074a04ac89c80190ade02dc05c803105e102e689c882c816f250489c86030be20f541ed80b70172301c476891b124216ac336890d0dc6404a05cd1a711d902de4a080190542055c1eb94250f420f641ed8531037611ec0d987990ada24e41d286ef227215bc01183d50022247c489890912361edc341887d11fe) (ReplayFast.packedGroup 6 0x1f3e2f487cf17be08ac6cf815f19c62ff41fb8ca3063e0c3c3ca85cb0f461c7c99747cf85ae08b460445e98f9e2ff40af8ce3158232ac2f48d9f07ee328c18787950b961e8c38f85230e1a2a32560c7cf17fa057c67185e9061e1e543d182d71b0a1c7c560850f080e34ea560c5c70b9614f2403cac1159633f23e7c5e902be338c210830f037e172c3d18c3306120c2c35787cf021a0b5456b8ca31b3e1db429189c5140a143411f88068f9f0c3c3d181bf18660c240af8ce315e23124288811101fa1f3c6488eb9195209dc6084af18b96173418787a3037e30cc185916306121abc0af8ce3059e30f457889c50a221434633840718c52bc60af8ce30842172c3b68ad71a26346c288852315e201ea61ec2cf0b96173418787a3037e30cc18591630612057c671823f187a1db45f5840d1a2530f6357815f19c62714288850d1266319a619c5e90b96173458d86eb22c61f546198c67081a2f62619c5e916361bac3ea82d51b3e30be2068bde8dd7312c16a8c828bd30c3c0af8ce3037e1e8c0fe830b0bd22b5c5fe876d185e0b5415e8c590c321abc37582b50a1a00546318ad5080e319a617c30f0f4606fc0fe830b0bd22b5c0af8ce317fa1db462482bf19121abc15a8015138a143464a8c2795aa307e2038c9897fb2ff465582d918912ff616a82d7190117a618787a3037e07f41858b1b0f2a1c7c18787a3037e07f4185830f0f2a06c42f44bd182be338c2878d3b080e2e246a44b1b861e057c6719047022233ac64482bb19212b5e56b8b1b18ba0b3c62f4b1b85aa0b6c67f4ad7991e31241688c9095ab172c2e683fe8f4f18d43d34acb85ae3222560c2c1057a32aa4a5c03d023d1e763ce8d1f058633f2499c40d080e2fc242ac6350c91214e206840b17f9201e6cf8bdf081232523cec2cb05ba33b21fac5c90b9624fc1fa8a7718e91b4630982cb0da1108e16684228bbf236430a885527f516f62ef8ba0850f1a0c24687bd233e437c14345518c22214c9fd442b99ee148c6794209988a0b2c60f41b99e22294a0afc2090b8e29b40af82090b9216f20afc2090b92057c2ba855082bf06e40af8807023a15bc104879d0f2a171c2e593370dba1dc419e90650855201e10485510b96161e8778a68837308244f6415f841215bc0d881b902be06344f685c90412161c2dec57714d5161e10485518b8e29b20afcc5502be08242b785c70aa2201c2c385bd01de2c8467d89330592207c654493399f60b346b745bd8b9208242b7815f0aa2161c2baca730aea29aa2c3c79d0f2a172c2e4877129da1b742e385cb266d15462a885c90b9a439c66b455199be08242e48c3c82bf17242e690e7041215bc3ce87950b9619ac33d815f0eea0d8c2c3839325fa16f449f83f5126645bc4a58a770aa235741708c9c94ef35ac1708ca28aa315442728b7a929717246358c7509c2318a49fc93f190231241658c588b7b171c2e68b2316422c6c2de8b130d06250e0e994bc927f4cac67e82c9195524ce2b7815f0a3116f6591848d1635161e19e815f0ade172c2e4820709aa146410485c9127e1496292858729811496563857115850cf62fe85ef0cf1057e33d85c90ade172c0d881b90c3e1dac33c818f0bea17f432e820724f6135487d856f036206e40c782070b921734873833d041215bc2e385cb0b92057c63a91950aa24c745c190ef1719057e2b781b10372063c0af85251265057e10485c70b922e34564855102be346a292c2090ade172c2e49195263a43ba19ec79d03720d7c2b781b1031e08242e385bd0b9a2f446358d171972354469f815f15aa2ad45648ac11596149419e87bd091a1a0c834442b8a3e360c28a42098412171c2e68a77086a10ec696842b041229dc2e385cd0952110c21a8ad68857252c104c5c90b9a08244a1842a94ef171c2e68a771a52111c6d74a778b8e17342548a771a9a422c2278c2e980f188433c4ad7a11630ca53dc00918e1252e4a5919514f6356c21d8d3494f7114c2208d2894ef29dc22684411a9929de6ad84351ac9252e4a58c410886356a4a5c459088230ba4a1c5ed0b921734873842d2122250c69a8459184d250e2298455188124fe2e385c9127e2b44564857915b124fe2e385c91afe240c5be493395ae2b52491c589074122663e588991781237e2a28a6c8bbf123c2488bbc849b00ec898420380ca49320fcca7b0a8229da0b4c61d03f1054e16c81a0800b00140988530803b186438d9314802f005c00e88de814f1fdca62401d9a9e005c43e801d03da003c4a5815312660e3c1c9824d1246029c04d8e1682a7054c3df894682a70ec444b80b310fa0d8c0f781ed29e2211c41f87f321c2357c49183950136301c0a9952108fa24fc09d81a902d2080c4a1856f0f8a177a6afc89710fa0e441269111128d353e81d873d18e6222a695c4591f1533d62c491a092330b8474848f992020c4447c48db8df61c7a00bc8db002e2ec2477cf5f1f420b2c77040179a56005c0078073112e07a40f58cf5123223bc48086850492073c18784a30a9d33d611288971232240434281cf19ea0c6c197854f107211f425281ab02322452695cd2b0bf5352e0f781e91a833dcc76c82cb1eb934660f481eb1a3134ae00b800f065a01cca234d198e36092267cc1d101a133d60f481eb07b20c6c76c4cd99b1e49646da4cbba4d6))) (q (q (ReplayFast.packedGroup 6 0x4182651d0771c11327604387b904b5326611c8122992b07f443681c5025e1e72648c7c30ee5323e1108979191304bc0e2434580760d12643c1b5035a063a641c17f02e6071210cc0c1075e02940a490510b8e086453b867f17ed1a6e34d8b2e9903444c2544c718c2e19746384c759fa20b8474e4c718cee0ebc14886350c8a31ae4bb842a98cf1f0c38f4c6398be50bc9bc4c5f808e02aa62ec0472729316683589cc98ab076c0754c4b85b23c1a624c6172ab61912622c7ab015531068a080ac987b197490c4bf181fa00920cccbf1033130ce31285071e91264e4ce8997021e264a617c1d502920632437c86f1459309e16a82d91dcd307e16a8ee0983b0aac12c802498233b9c8268fac9813530c7cf4bfd9dc238c41388f78960b06bc0e080ea890f4d3418b831b090e2c125fbc10102712a6ea3f8a9a97e30b843794beb9e823e425f4cee31e8a09a47d443f38c2600d41f94be5a52e3dc20f2c6df03c92f7e7188ee104ce3d0a594c5cb05692c9e593848923652c9e594849f164d2e9e5d38bdf1ca6099c7aa4bdf84d209d470f4bd98e5a05525e8c2c50a312ea616d82dd1d1d2e9e7068f1704de3b3a5cdc61726212e2628384968bd317a493d44399c563e1c21c8f849667434c58dd4b31f2e10cc7c540e792c6039a578c1d50b8d0b9e1738b9b1cdd054612b815123ca41b256bc61727d52b561a38b9895971f148ea4ac187ba018c8054a8d8c2a4fea53bc06100ba071235cc1090d722cf24e8c53302620492452c08f0389044630b88a5284d018e0888062849b0444126498d822226324c2c1111309254e08889529347044475d499f82223eda4afc111209d257608890c6927f044473049338222385240ac111102921c608889d090a704445d4480782224d7a3e7c11129f91eae08894668d63044435846ab82221aaa3d1c11128ad1e760888e94897b044425e4795822254e22f4c1112009173e088937e8b9b044481e45cb822247e22e3c11124ed040e08881028a7304444af45238222430225ac11122ad12ae08890f8885704444ae43f78222420a1fac11120f10fbe088907487bb04443d541c582220712162c1110d624e9215dca5d0a7229620f2c9770e3d06c6088816b20f1057e088806308010446088840f0222101c0d885cd2746350c2e685c70951016602c823f237d0446088930f036104460d881110b9617340f28d2502be070e29f8a2c837f17dc2f7864883630aec0df8bf1171206c44298bf6837f0f7420382c48363070c2e381b10b9a06fa15dc1c30b8e06c42e6840d082a0b145c48d43037f4654255415f8222171c2e585cd164e0fbc5994111837e54ac1fa811117123262088c11107ea2e241fb8c6705c23522088c11107ea0aec0af8ce32766143c16243f587ea04440af8ce312661034894850f07ee30241708bd887eb044461742c597122fdc2098d24822310ac25a82c507ee04441fa8c8109ba4c3c28d85ce82230aec088815f19c6172c2e68187007a4ecc6f8850f19e2101c0f28cf288570b1415d811102be338c2e585cd0a46061c01e8df10b920ffc2154523896a0fdc2e683f50a464e8c63344b5858a0fdc2e6810d14ee4e8c987851b096a148c6a482e1193112d61fb82c514ee137c2e743f787ee06fa210c61f18390aee0df82bb07ef1c6c2e385cb16b10aee15d811102be338c1fb8cab19fa347c16d8c8101fa10845d38c0908264c6469d442187ee0aec6558d1f05b62f4464043f787ee044467682bb19220b8462f80fd02be338c2e68421007a4e8c68981250a1e101c688442187ee0aec64882e118be057c671842126323442210c3f708262faa1fbc2bb05ba0fdc64a85cd08424e8c60f442185ba0aec5ef83f7082632521fbc2dd05be4c7c62442c582be338c25a842107ee0fd215dd52b037f06fc662420980360982088c1bf02220b1c16282c304120aec62e92fb191d08261048c8085771c6c1b1879503620aec121887085771c6c0af8ce30b8e172c62485110a79044608882c9037e0aec64781bf26ca2fa45c4840d1a050aee088952b0592321a150c9a1133e15044d14111854206fc0af8ce30576044462e952b127e1db4a92871b0c3214343728c630bd2091c12745e988262f62088c1bf022217a40f18c8e8bd3057c6718111030e05a49d9850f192a309c2e4c009248908266868169195504460af8ce3030e044415082cb2766143c69d85c90412429400a8ad5080e35222e4c15f19c604440c385c70b9216dc3b782751add0aee0df8cff18be0aec3ce816919210aee62f81bf19fe057c67185c70b96144438d853c837f057c67181bf0bd24d945f282bb19821abc3d18c5505a233243b695230a1a104c66747a38092144491442bb837e057c67182bf057631540888cc88dd70c4486789fc837f06c40df830f0f461bac0fe830b0f2a433c38f90548dd717a430e812323e608e465982d9189517a60af8ce30f9e10842f4830f037e172c3d185cd100e2a3456086eb059e2c6c0888d1b0616148c8b18d128dd7057c67187cf0842201c2f48a8d15820b542e585cd0dd6458c63a852318cd2a362e6822b044e328c5ef852327463262403c5e906360c3c3ca85cb0362433c52c47cf97fa201c3e7803d061e17a418d831f0f461e5438f8a8d1be12b0665185231b3d2a360af8ce30f2a06c40c383c514c1) (ReplayFast.packedGroup 6 0xde45544d1b851e346a55cc5031571273e2be89ce921b1efca01442389fe108a46ac5fd12191ade79e88d482a31adc76140c5818a054244cc32911313cfe248919e9e7b506c00b4e2f868e17bc2f6947304c112d60fe84b48e8b1ec43a2493f875224fa0d0c4eb03412dd61c08b7493bb0e444ee44bd8cae12f221cce2f08723e4c21f8e309d470b6c16e8ea29e633b747c582751c553cbe7348e8d04ea37ea247cb7d16d6123c4df4f2d8a36147c2d284d49e573e3476e82e11d053bd616e82c71de92d765ae8a5c9cbb0c6c5314b5d94620c6c5044b4f88a63e722c7cb67169e163c5ae4305861250dc097424d849a07ac1824cb9886a407c72e843f201910d621a8cb89e4f3c9c71a91971c613c9e7938f8708ae3e7a793c45108963e2a792c6f516b13c8e2068fd29e33502453642f385e629c278bd32d14b93c5652e8f1394620c445214f0f98d6260c96f4f0b820a0712783ca53062e28f2781cce508ae306277bc317147d102e2058fd5080e3f6a779c2e3059e3c3a763c07700b63b1a777c7af0d821c3a707cdc708263e326aec7310d7523fe46f8b7c86ef0ddc58548c391fe230a6a9c67f0a65156e2ad8e0f0a3d2d4e2c28b5292bf040c4af4c399aa630e265cccb9226e35725b0c5890b062d82775c53f14d13ba607180db0389094612883dc833304340cc4ecf9ff20ac21ecc3d91db13b0e1a582b2885b3b0c7674091812210b276acb33266d392e05180a500492bc61cf8af1072d1fe6a0987f89c8b1aac9784e418f361dda645cff71c8a115c7f14be78f760ed25edc44908a23902471c8e3073d08ae4368be70456089c5ed4be790da2f9c1148c8a8817103c2058fd297a307f410e84b590da12d2101c3ad04062f42617cc2f072d080e10186f49973403489b8e4e95630ab41974aab957e2aac1c08ab086e70dcc5554ab586ce0dfc55a4aa986ce0dfc554444f86be0534594835a886b113c21a84471c95067e0cf8cb88ab7147c28d81750ab616da564c525171a2df42bd8ac88a4b3c2c29246e38d561b8a2dcc39b215e16e2190c32106360c7c5304321946a0c845124ed39c623e1c7d08e871ebe22247ce4ecf9f1e101c7c34ecd9dc23ccc1138f6a9d970eac0e24ec99e6236ea761c40f08163e0a6d8cda11d8636c2760c3ef0206146a6d6cf2d1d8136366d68d8d04da36526d6c26904e636b2701cecd1c0609ac1388ed49d8f4f1494d41538056054a6ceceb91e2a10346ce4ec384ca377a75fc67f025e39ea75dc39f1efd3ae620a840b1b31253e70383d7045a08ac4a78da69d5719941ee4e3f84e238fa750c27304ea38e274fcf651db209cc7b84e9d9eea104c6dc4e99a64e4efc0af4e979832339413a8c849c3327e44fe831d1419381e7a78e0704de3b22703ce0704d2386274ace271ee209dc7b247df8fbe3cf489f4da99e7e3e2a204cbeb1b123cfc2048da88a5714ac28d4e91996a33941348c849cf718c43844e79996a09b46724e739d020b847c04e659ef239946dc4e67808e5332732c4111ee9398e65a82651909398677082651e852afe1bc8385070e2afa475d1a511d609c41358ec69cb34c2472c47db8fb63b6c71482751efd396e37d813885e729cc52682f31479396665a9273183138be21c844b086638ba72ace2504ea3d8217fc2ff0661394e5ac87070661394653894bf14a537ae06e8dea9c8f104c2068fbc849b338c1844071807601c41264e43837641ec14e4e3b811e4ed2611c013254217222e9d28d141109362e9824c8d8f308c20991950d8d388e1a382b30bfa4d3a70fc24926f644aa70dd1a7072d385e3838b589c2b149c1ee4e139b6a0922706c3a92a221f2c38a8e0c9c23023c13044c3898616da706c99f243138061d480871c01381630b8d509c0350d449f4dff8b9e43326fec12f066537ce0c18d029bd7035c1f786ec93cb27940878a108c1b184430a860d1e55379630c87550f9d33de1b0873319ed1b9630c86ab0dc9378e5e3909698df39cc63786c69b6b18d43ce4daf933e19e26d2c61726a216d43b287590f9d367e84b88f49b0b0a441244d83902235fe3d087930e3d35d60a7807d020535be3998737130135ae9a4842a9acb18cc9304d63a64e51d26b0cd611bce103c6f94d61882610548074d5f8e660d821a6c34d102935762198e589ab714fc52c47f98ff2258a6a8c99f0ced25ee051897a9a9319946a447398e723c9a126c03b278209326a7c61f268935363d580ae9993004c6644d49869e09726a1c1af0382039269fc25b04ba002c2f690609a773b0c5414d3580c6100a696ca77043534a668f87ab02a934963cc834b061933ae3ad8cea9a374c8c0d68d1a9a3f038406c81c49a37504c2fa879c9a2f338c1ee4d138f320d2c1844d119dfe3ba41668e6c95df19c45774d0d8f861e52681c207214933fe25a822085fb0bf41ee4005a1520012128c2510e06182267ec5fd04c10aee15d882a99f747241b08cf78e6e1822679c9c9091a2752678c0452729337e66f912a99db040c8a64ceb8ece0f72200c9850801338e38287010c11198e33183dc99bf17b49a747198e261c641ee4cd7a2f64a4214cc8230531333e32e86089993006c09c434d869a0712662c7590eca0f72660c61d225532e65fb81c49967374c2098fca92e703b40e0897299571bb44b180948d871b0c08b4ca9a39a)) (q (ReplayFast.packedGroup 6 0x290a763c6072a1a048c1cb8c27186a341c60882d71d670b0476b4e558c0e2bbc6bf92df0cee393ea868e4f13f21c9c0918da70c6a192430d8d608cef3e6430b86770c9218c46624e4faa22181ca868f9902462bbc1cf8c270306397c9b58c758182504a620cc751df12bbe72790e915de310472a90b498832bbc7278e1918822bbc4e08e189caf040415b4aef9c9e43a45778f9924323a7a72ad0411ec92bbe727919515de12cca664aef9f32486472791951be21de48748d610e4e2bbc071c0e313fd35867c584131b892bbe3bc8ef321aa2bbc2308e0f05ae3c22577cf0d1ac207cc5774e4f82463e6490c8779136938e671c8ef904ea3f3a6fcc2b5215237d26f8c1db0f960f1265cd3fd14b92b465ac94c7216a2f0c18f9006936b1f6c475865d0501251624e84991369112e4b584728467112c7f440b79bf208cc27880b6918b23144a28eb3202e11447274435886a32e472a8df09207240c5684e0389062e825cacb951c05252608789ec86930bdc1a481c485cf25241734d178eba1d4468b44058d22101272ac4551cad298652c854114c105d60c08175038936b62498b3680ef4c3c03b941d00b601e406f842c99f736b479a414d829a33ea6c9c0af199235326c5c17d02e20712690c5eb231512362468e68820304047854baf9e9219ea5d5c3ef02491cee3e487c50dcd19d639785ce885f27ec18889fc881f492425442638c3e267c33a41a39da22eba03bd3c500ed038e8008a2680ef103c0d1803d1b163c7c0928077085e1934853894b2556015c7cc807901b6038c2e384a92492098c39d8ffb1cbd1cee02d8d7f25be11ec8218522885f068c78f894b081e01e4071803d00ee3ce421783a90a4605bc0b69263078e1e443e58ec6885f068c78f894b081e01e406d80e3007a01dc02b85c7024a3ce419b832f0dfa4f0c6c98d2118ae2e640b785ef25ae14520d1d30f0e7610bc9658f530346193403c8bab2a223e5239dc64d075a10bc7a981a3081e1cec25488df0aa634ac231855d07ed1cee03c864d1ea610bc5d586fd286e1f248bd8f990c3251243248d170ea61cea5d5c64d0e3610be2178f530346382c72a8ef717553956705842f0346014c197442f8346382c21790a7184e28aa217ce0b0c9a3d4c0d1840f1f321c742178a670aa634ac2ae84630f2910be217855314cd068e3268f391eb63e640d186dd0dbe1cee30c94491312193403c871b2a221c5c7cc93650e76154c695855d1f720fda39dcf1f1e723eb468b88bf211a341c39d41a39f324d947ad8f1f09ae193438581a30aa640340cc8e549f5b4b2c7d6500d91aa341c15b4f5b9e3e3ce432686171f32532432489771ff617dc7ad851f1aca06f44ae85b4a013520c3578ecb820a040476582b2984f309c76c8e7f05c23dca803c313148d401615e8e689fe339fc7b982cd1eb934ae7f88e2b1a563e227f8cff108a6115471a4ff19f52115c7194f3b84de3cea7edd0770aa53e567d68f511f2a3bda7d6cf0717c9341e72f83470fb5154e7d6855298ab0c6c1898a3a894313b427a8e8a881f4c3c853840f1812185c9f5842c881f4c3c2078f27217e3f6a243c76b2a7d103e207848715ce01e2243c40f1fb6121c62a80bd1fe1121e250840f890e4d942078f30890f01e4243861729924facab5448780f250fc68390051c323efc2168487277240da802cd07081e3d9a800c31b14a53ff67b384f51cfd3bc676c8e7f05923d72683d30f00f24f147788fdb1a0e3ff4ab594c91e4d3ff69f586171e4d341e6838f269ff71b749f94ef180f23bc41d4943f2712076c48885e108fd3fe62ab880e8cc7197c33144a18bc212827f8d3651fe12b9e0618c54935726ac57384a515c93fc683b8d071cbd393672694e49de30cbc19b86fd00f23ce49e28f1f271250fc6c98fbf1f321c6c7ed930f0346382c5be849f16fd364e1d68d929c9b155c8964df19c9a110c8034c27984e39a416b8e8e891b0b7c77342c7858e0b7477844879692121c2464c1f983e3a1a6c9cd931be20c327f6c6d11eb938661908e189fb74c3c7ed4fe79a1a0cba7f2c79519fd3f6e7ed842c9fbb10ac662887c9fb74d9403c93eb27464f1430b906f11da3d5ea308e5e9be300f47ab8df0891b272c500848d141139ce7398eda96330e2c1bf8b189faf03f4a584ec38f961bf47614fd59d0e0b847d04fd38cca198438c4fd1a81a48627e5c31b10553f1e4cd8a6f094a29b27e0c3ad0dfa267a64fcb23135e129459041998332327a7decf9905013ee67818cca9f6f118499a938c8eeb1f0c3ba4fb3835a11ea68bc3ad1a2d3ec618b8a489f5b3eb48fe8e349f5b10f42228e2a85730ae472f4fa5a25e451c3bd4f998bea17b43244eeb9dd629b25d5cf671756101c7b44bab80b62eac5f248df91be299a7cacf3109ea3cba768ced1152939c61ee88111ce1395684e8f2f18223cc4847885111364b5472a8ed685df14d4297813105dd3e4e3cd86bb12d53e365ff8e5e9f0b16344f74ef794063bdc4154f5b8a36147c26a85a305013d5e0ea85389e0f3c1c4ff467d96fa26fc2528b7e81ab035433e84f71f553d5672c8cc511d53d4e30b8f410c913d3e25e92189e97258414e4f498c3e1d746d74f418bd6556a47ec0650c7e23f22c3c58714d93b0e194948a983b07b460e415389d6054a008cf3d002110d623e84349553) (q (ReplayFast.packedGroup 6 0x40c21acc35b06b21ad49f645918d0a3b122bccac90af2164456c4b3f8b062d4a41ec5830af22cd2161c2c3107916e626691d30b71113e22782b323a6268a227c35f089e06d48e98d34897b12f414042c7858e3c82161cef51e520b0c7e44b078f321e843d282509577196cab149459d960ad224dcc9f128a126a398c177188915b610e84b50e5e07f4436821d043634b425a8013002a2f6218cc7310ad90c5618a8319063a0c445a0431586322cfc18a8b5e886f112421b8fe0956b2ad45a18aba863328d458a8319160d36f66de82d905823a4a6decdbd1d4d370600a92e69b7b0afc7dd4db1a12e40d26c9c9570ee5229604588a49b1b504c1a64a85950a20ac18e8a2a9ab73d9c71384551edd032e23784030026032c758906a8a9315245384c559ed63d9c2088db6889741ac22580cb08052d466c68db095bb3f8c7f7843d1fed288e1758a2295a33a3473b826f1bf52a7e124819e952f4c2c755934e851b06b4146818c811b02340e24a079462281c52e4a8f8e5e0e52525c19325f61de2520c5ef20c1281e18e8a96940b046c0b58063004926860e489a09403356c52e41c39e26070c29f8311148115065478a990a822a7a4caca0514c60dd4525454794ce29b42a38a70929f1b6437086088b731ac4266455591f6174a217c9951e46375218bc317085d017e02f846e87ab28d42a38a3082ab00540aa432599c636da003cd77000e37020cfcf53033d08ae19283d503e9067e115864d0792067c892861b232a1f6c72f8e970aaa4abc37c86488aab07b43e488e713b64aa41cf875516a1067e115864d0b724abc37c86490c3a253c326822b0b724abc37c86490c3a1bf437d860725be15540df8ad1299a1f2450081dd01b245ec0c4927b1b263f940cf804311f627ee0cc89f88b73048c30c864d0e22155456885b913f63cc22dcc22b079219343e48a0122f606243b691850b7115567cc822b079219343e4887d18aa2b7495786070dfa25dc3b98a070c3a155482d8d890ce63c1a56ec6190c9218d409185559f32193456887db206a021c12f924910221552503ca631f62283a217c42f15b9280605693a72551028650080a1013e269a500cac3013626fa2aac22b0c9a43a40569035234e4aa42d0930b272a00246de88fb1416281c50789ff0aaa28026ded5291c421bf44c692ae9b4f10ec7cb4a0d80a615245064d9d813638a231dd3b90c7534d608082b499c7104c7b34c559d3e3d947b890e904ee389a5a8c5cf13052b96319847a92a707b44a94ae395c628d42a08ae495df18cc69a4ad19afe1864a244a8b8fb6341c1ca495392a60c4a52ccee11b7e08b47b54a518b9e1822521c61b22d928ee671830a8c7748241fe936f0c760c2a14fc691053d28263038794853f033414f4a0587020d9c52841558026055453b49fb8826101c32486331b79253e79884131b8a363c13a8d76863f0c7c53748e78cc219941fb46d38da638e471f8efc8dd74f4c5a846d39c723a8447346cd8ce24cda33bc6d30bc61b32325c8451146291a1ecc6711ee1079e0f38698862f3154512831714450c7e3378a7286271c5c388842b0d562712115c64d062627e4189822b063e15bc50485450a7e280c50286fb0e3e4ac43e58a0f13fa282c1c3849f23410c4e115831f0ade0c4c5188545038628ac37d871f25621f2c51b8a250702468424f8a32862708ac96f8d7f0c0e0f6418f856f0636192c3e58a5d0a7e1f2c3e18e5d070e0c6c52f831324722662325c3dd0f2a290a189cf9903e60c4c18d812314be28ec52c8d0d2412493409b8e5d050227841c3866f15e23c12115c22b13f208ac1ec8717063e28242a2853f140628142819089101e27ec0d586ea84570f644a7864b03e608aa325d22515150f6618f856f0cee0f643038d7f25be282429f8a050df60f743e589fd0c96282a33bc31f0ade0f643038d7f25be048c76c81f31462070c37d83dd0f962894519864b893e0e8231ed08920b614bc298863d27b90c7e33b831f244a093c30c864b25e218c43198b59298e42d429781f30a0e3c224cac413080e375a33bc677063e0f664ca8619244a192431a83d8932b27e430c9449132a330c1fb49958e421af45048a0b0a8a127c50189950dba283a521c6fb148519de18f867715a208ae912822a95a30c7c33b894f244a07cc545c6190c9218cc2598d9c929f48944a7822b951608ac30c87170e22512432483dd0c6a098c6d34a8b9462151451586dd0e4d253e91281f3063608ac30c87170e22512432483f70c6a18cc39082631e123ae48ca894f151629746f881951a912a2e35e85450a7e3f2c36e850713a62a2c4ca8a8e948f19bc34c4995870e19bc413910d0d3119de18f867713f228244ca854514061b74507853f140a1c4430c83870c92282c31992392506446a33bc9f90c3219243199511141227f429f8311140a49344fd431f8cee0c7ca639291216a07cc76c9125215a43b218fc67715de2d64a6390b515a20c4c18f8a4728ea4254844920927722b548974677a5be35fc57786771caa048c303950d1c9e3b1c77995330e4e3762779cef31d8f181ca868a0f1d8e282a727c6071c9d3bce0f98ed89da3186c9f54ec78cde3dc272acd7f25be2bbc33b8e550c0e2bbc76389f92a1a54cc3938dc49d8f35fc3038ec70f961c7c3ca86fb0ba6290e1898a410a7e) (ReplayFast.packedGroup 6 0xe7c0ea9195048608f42f883310c82190c38a871d029a25cc327414d873e028c0ea919527be147c1cb814909524924789814d02a22b044c8414d829a33dc39c8d5f09a644b4363893a9e2750d473845f1a32a07747838d75132114ae28f851b0b4633ac2f8852b18453c367838f0ba64e2642784c39b290e02bc0438cf69e0f077406184a701d92cd6948949116b12abe5908b37162e2abc1178b349b5b3c1c24a8dac9e0f2c8424f8b2291e33b3c4a281490e6623c41af4f058f6e49c46484bcb810e2f2a058c0b10d3d18de6a4890707b902c631b80b096d319c45b4470585ea25121fec3311e0e3c1438283fc9e0f0cc4782808f26de0c32047c2f7011d3c1637a8137011f023c0e2431fa50e0c7a73dc00517ed391e28c853c988b147c641867f188937be3268f990bf6185ca648fbd12ee25725ded1a116251dce3c9879b0ee52e8e26c84ef205512065d18481177936664e2875307ed26164c284028d633c247238d988be31d9c67586b11cf5131e26385f089c33dec7be8f7509c23dda520c2b10566003452048f1a12e32742fe894486af23c41ab8a968c1b183487a4afb95f6421a6cac2771b292afe34191c68eeb185c25490bf285e11ea1a9c87d12ae1dd2047c08f06a633f472b479f87fe15e23cbc1891b162bc43cb879f0ee12aae55f8aaa9bc74b9c4c84dcba7624bb26cccf091b96101c6cc4bb9a492378a2afcba7080e2ee2048c55f0121373658b837f155d0dce78280e884c71e643c7826286db0db41b94951a56625426cccd991b9a0b2c6f74f05a8d60392404c68510113bee45787e922bd24de0cc895483a324dc0e88a5c9d6b111c7c54bdb920e397a119cbdb046539267ed8e5e846708cc7244e6388a610f475a4005a49a00126e3ce6111d5363e7318cc69b03187c77d4b61841e492259fcd811b1e371a58ccb1507422cb2555cb191555163e2c78b6116962cfc2c741d183a2266272ac38123b92ca672a8b288e6302b402187309e034b347a74eff867a315a77ec37929793bee19e86e88dc7187c3714edd9fe627aa758cf8709ea3a1a753c71b231921c64c1897710e135760d688c0896b12d411144c38b6e130c6ae4ea394ea2a0c248899c8bd317a453d41b1836e06c274cc7c5294d3a5e79e8f4a829b00840a64e75871a47d272cc7b52a3938ae28894169bcb396474b4d1b836a346a149c66105252fc60f78bf0999f07b46674d758c663a62694c0211ae9323e0f58c8e9847038469440c98192308a10cc0a3043132ae0378caa8fe307243f8494d929a4b9a679c7611bc9318e3108c62992b07ac64a41b1835206c25e2c089178916f696985bd19e525e64bc8edc95670b4c82b8fb495533de4718826b1e8516f625285bc92f33dd41388e2a832325e40c8436d870a2aa41b68ab29cdf1e448c44e6d823a046c0124e618cba510c8f04cc99dc609947a24b0b9cc23de2046c08d19923ac255dcee71f0209c471b4105856a0acc082914a86e72aa41b98b0a905f1f142cf882e845f1efc117490b92162ffa149c2932825023655d808d1d61312e19b819e9883083c90443d587aa28aa549c96120d915ce2b98a9285a7310475382d3189639ba169c2d305a239d2620cc411d463bfc16f8e6c9df345b447d4ef5a12a2552779cef51de53a9e16a82cf05ae3a9a6decdbd1f5d3bde3c894a88ab314142ac4ef59dea3a3c1688f809deb0b4c16c8e809de73d947b982df1cfd3b3e08082b09d9707043d4906a828f051c04a4ec7875a0be44cf4ec5a4565112346d06b08ea1a342014d8f85c2363a439c8731f35019682d877b00c93a2e5c5896b20d537b66f6818c89d73e8c74584eb1f553ae61238076982b2cf42fb8c149d5745ec5ac452382f205b42914ea1801a4f9a1a5c2f906960f72749cb8b08f139561d582b09c9f214c0c54e3f971625fc23a4e3989e6332a11dc23b00ed38863e28efa9c2b1f148bd4dbb8d6e4c924c8cdbb082626426ddcdbb081a3e0a6f4c23d10a91ade89786b687ff53dc06480cd07fd17e62fc835f0e660ad235bc6b7277217ac9f04dcb9bd20b2c6e54df186ee0cc26eccee71e6e08a46e34a0582ee28126ebd4071439375606c9280977f18cc3188bbe9a6f1d443ae87ce9a6b523c28f4c9f92164cea14acd3713460a547674c459d823cb228ecb990a391566358855893e31ab435786d72909046689791a920da12b40d681188c07492440884ac8af344bc656877a81f74294a4e80f901f6347a292c5250af2180a461cb15168a0dbc55e46b7a25e4ee435b9463052d223e447919d1f39223ea6e8e2b088e38c210fc2230656087a008c0110c7306d40d6818a86ef2b64092812f01fa0c321aac2f705f20d5447881c485130ddc144888f118514fe4f9853f13e10196032821b0c72017423d4377911e0ddc1444bd9a08e42a428b46938d260f725c5c0c717152d7e4cf94d907b92d4e4b584ac879b1e4c1e642f18f220bc25a1d47109592d063428112960f2c1c29942c7858e3c0256cc00b25ed1a4e25a86928bff18c44ae4559a2ba156470a85fe95a7469c2594355838a0d5472b41a795a62af44d381a715992b26097830c92072ab458e857f165520f600a8c148bff1ac48a9435b8bfe0d6a2b8c83d163e15c459046b5a3b60e9a301c52512062b221acd0890a7907860f0949b06b10d6e301901909b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6443e425983de1bb4105cd7f0ca5071e03b8245018601b409880dd0036025c69480a700de190c01081c72ad637d426241c78f4225c47c94131818601dc0538247271250fc58280eb03aa04c40e38d7f00ee029c0988021048a55ac262820b099237d2105c6430c8223b44c091650cb6397a0e3c0210c861c4438b81c711da1aac3318980838f00844f8896a8263030c07581c7014e01dc123823f287e0f2c951824502621bb4105825913962f9212cc077048e029c9518643047e50fc1e580c301d6071c09886ed08522c14320825900ee091c1228107014e19049518643047e50fc1e580c301d6071c09886ed0852260410581d507fa1b7c38b86ad0b762c1c462858687fb01dc37680c301d607549518b77073e2aac1698b251efd096663589831afd082e21492188263240443e888b0cd631cc098876b128e23e46a5413190fa0d8c44b86852971029e9878bc7020e01dc11f806d048a091c112921904b204c414192490182204487b847f28f23e3c7cf8ee11e663dac7c38fa1041600e416b8801014d04c612c8bc724324c3c5d8810700ee08fc036824500de091c4a5847f01860ff472f8031206a3a4406e93bb038a2d6409889a312fe2c6a4d1d2090cfe394493e865287fb030c5ff83fd0d1a38245f28ae7241239424a5cd9f181109665e39219261e041c03b823f048a037c254924904b23e342a9425980ee08fc08380df178e4864122824704b22f947289209266d096603b823f020e12a492480df178e48649878255048a091c4e080a9063e38d477282671e8e097412f838d0036464c4a58b34820f041c12c8bc72432268a12cc077048e041c25386410c8626dc0f687c9261e036c06f83c903ba09140378d0b1c9237943ed8f3116862a2c95581e50b524614760839b04b21bb2545c7db1bca2a2c79783ef268d2a2e27a8a66936f1f2403b8107094e037c1228b4311d6427c72f474b8f6a1d2a083cfbf178e48643268bc7048a268c4db930f22ce041c3c9919b11da295e9d1842c936f077452b910b2826397a4d1c9a3094e4e8c3268247261e0f240dc8f69080e3d9a4d1c4a701be193498782451c9125ce3c98e4091e7185c6359350867f18cc19f471d8e3a193227dc4fb08a6177a478c59d097e26dc2ee8799280119d61ee82f913450b363048675269d0aa616682a88f2f016c92a453587f214d2375c0ad217612ca0b2c1c9013a0592363c6eb0ce62da22f8d3af01ca030440a45e9817e2c4217ed2490d220bf2295c64306a502ee0a6852b017513a6274862106a514ae32187150e3a36ba05dc0bb02d217a4074922f204a010c2958df301d117a605d814d0c8605a42f487db10fa0f9c02180e101f6028c0b58d1f0cfe2bbc4c845e9829a02ec2d685e903aa061c95483728bd302ec0a6864307ce4a8c2e4839f072a1cbc255900b132116b60c180fa829b31240a69027275e17a40ed81c5017a065405d81690b5917a605d814d02d217c40ea936b017a17a22f8c331017605340b493af047a17c45bb85ac8be320443d08a8b061917a68c185ad978e0d5e12f8e5e829b02ec021814d10fa08f41ab922f204a16b468185e90cf6028c0c28e6d05e21f8c6f845ad86ae409491780bb02d20534021852b9a0617a4051939917e2119e64e903486af053443e80bb0086036407080fb03620714051812f0cfe0cc48898b58829b37cc05dc0bb0c861c5438e8daf01761c7438a832b029a08f412187db10fa190c3208d932546465423394cd01b2038425492490a5623c481a8c9d286a0d5a295caab1d39119e8ca864103ba3c1c2ee846702e6057c4c844679e0e465493d8f0a81773124121814d01761f6a1fec0c324922f2a05dc14d047a090c5e380bb03b61f8c1e382810b5902ee5e3814d047a090c1fe9219066202ec91790250bd2119c6b143fd978e46540a6823d04860774783852b212e03041fe89908b5b1e4c4088db088cf2ee481a40bb81c203645e39219029a08f4121833108ce14ac84b808f10221e6c05d93f68a572f1c90c903488cf4d3c81a414d829a090c2958467254606541c78bc71b4a097472f44678a56119c30b8da50eb250bc25544678a560534074847d275e0d8c11e8243061e16b41b984a9038e07541ca872f0be25434255856f0d02119ca818d07140206648d0854f166d17c61b981d5072a0cc472f83470dea24da2d6d02703ba1f1407280bf0b5a0e5439787710b5244a478645ad8b5a0632295c14d275e090c2e6852b03b64a8c0ca8bc71b1a397a295c14d275e409c578839f035a02fc061818d06e64c9c2d5912913210536121814d03b64a8c1938bc71b4a17c4884838f269e1b1c295922f204a24443cb452b840e465425492910ff214aa363c38f178e4d3c6d281db232a3c1c6ba84088be34a8c6d28bc704aa2ec40ed91950be21b1c91790252172436c48894130f2f11fc47a46c781b22cd405280a3188a4a422f8c1db1e0e35d48ca8990829b08f42f8814d0d8e190432187150e3a1e5c8ca80d901c212a492489730722062447987750eb22d7a479c51f2a1a35ac9a4872d12be23ca4b9c4a9290e10ac3fcc46713211b1e3638797a32a5332363c3311b4a2ec42f880d90d8e0294051812f0f2d1b1e11e80e101b20cc41ca83491e49053611e8397073e0294051814d06562ec45e3812f15e2349406087f8829b) (ReplayFast.packedGroup 6 0xe245758ae906f62a92583c0c11d2d2c1606f8aa095e719ec19e8bf3189a02b2578c4ab033d2b9e112807695cb00ec9ec4ae1857a3d8a551d41118ee11ec3cc956e8bff185ca3786450bfe16d2550d49518da015402b8c8295170b842ef4743808602aa2bad43115ca19122b9c4531b4d0a262ba85890ae509ee0c2877884db374c2068fcc83e3339c2738cda836f09ec0db8ce703e2465471c41f183e232149858cc7196a09b41f88ce483e306dc6738097232a2f5465f8743030a4654665803903e20eac1d48939198e4cc43fd889b0da21cf41444743812e46545ea8ccb036e2a2c6608c850072339c65f8ce109f20b2c99885df0ff610ec44d8cd30da246643a18cc6951708948618939844a01dc49c41b7a5f64c2c1d69047036e363a0e1c1c3140106de98581b70752060c4714a579dc638cc13a8fa8822f00dc08b912707c1294630f8d36941b1ea43c987a11c09134600284d093e3030408f418ba69e38440c549d5977a2c82236c08b08d926de4ea91a1137526d604582931fd612aa23ac473052611d24d1c0bb066d0f163e383c484a32c1c0de8250878b076c1e243558b960d52119c233191525fe36e85af0a3125f63c882f9165125c611e85fa92c71c6c326494d85d20c8a4a3c613005a0b5c11681f492231dac6a748f98c3e509ca1c87191a9d23de11f8076918b090c8764241848202ea1c4c8c507120e0c57048c595420df4551448d9ce62ea4246488b94ee54a2444c96128f5213e3579050907b0d64198477590fa1f0c32086431b251cce36a898087831e441e046e38ebe1d4c3558a508d8718dc5f982b68d5b1cbc80146379bda064a2fdc61b10a914969a785248ba73adc7318ead08823aa22c3c5c30b822e0a033c33100ce0cda2b1c2590ee1149671d818c89c326cc57b8b2b02872cbc0a18b0e8997213c1f044c99ee23cec71344c784c2096c2fa8661075e10aa260c7a10f520f347a4897288db3bb414983dc8853373c6e487411ba10ff628f805287eb29eca4a435586aa25121e5c5ef0bd620f459e43998ed21b8a01fc023007e091403a43618ef23bb4a86433f813e4cda199cf6f1cfe389c7b38f5d11123dca157c7951cb50a6e9b4899084b31ca4395898084a710643ee88631e7d082635280f30d85071e03b819e8363196c118414f90fa041c0ed83a9029e0fd40c880e500da01da0a7c0bf0186053c92181b108fe4a245fe41b181d2053e0618c80823f01dc07640fb830a03ea073c0d90362347a06dc14f01b614242879263298e174c76889d281b701dc861814f020e076c1d485fb1f3219343e583c7038e036c1fa811f0182030ca0984c108de102206dc077020e076c08d80db0306039a0e3c07715ae264206dc077020e076c1d480db02360ccc4b187cb01ca16b41e3414fa186076c1d4814f077e01ec03b9059030617c472f8e0d1b49053e0ed83c70f9628320a6cfeb07b9041e01e8043032a01240ed83a9275e041c0a687cb078e1c5431b8e5e829b053c0a6804303b600f40728195281a504a0a7c1070086012472f414d820e0ea401e8043032a012400592a3029a053c74d8356829f076c1d487e3071e053a083c03d0086041c1d4902703b64ebc48880e900f619eca2884a8820f00f4884811d020e0ea495186e70299041e021811d007a012488481db075219ec08387cb20b2053e2f88e5e820f01240ca8333020e0efc0c3838d22aa471429e4107a21226d2010c00f0042049206dc11b023a076c1d4896301ca06c40518c88814f397c68382090561024e15882b3003633f2037d437060e1abc304402380ee01bc053864320c6008a042d4b70171008e042802300ee029c9518093012b294c51e8311144d024e03b823f048e482404281071dd502160428077014e190c3208107048e12a40498463012a4c4432d88591e1d025608380850952024c03b823f2492037c1228f8c8127021406f85530cf6024c083808501b6029c3e192190eea3f644cf409390b2071c083808509521ea407b84c501b6024c06f81b7012a01dc66581bd014e32ac260814f098e16cc2928c38829f029c04280df00ee01b4579814f101d071e083808509521ea407b84c5036e024c06f8077014e091c63982811956130414d92de812701dc04280df014e190c320824703da024c665933d038e333c32e91170f523c3a0e3cd5704a630aa049c1ed00ee08fc08380850952029c321864100da01bc12382590126071c4ba8d7e838f037ca1c8552812701dc037806d047e029c3208643010a041c254825903da037c0498fd90856071c2a94259867e3c6c0494023810a01dc1238245014e190c011409383da03dc4a980930cce459464f8cad004a25dc39982af0995071e88b8cce8047037c0118d0b17c902160428a56826313fc2ef408580ee029c036824500de030c098809701ba071c3888085003600846948d53041713142164085814e071c09880dd00ee190c9518641020e01b4037820b0dda25fc71f8e4b010a194ca34808708523b2c745894d0f3625d423691330dbe1abc63d82891e121382105c601020e48644b788f6838f029c03b824725be01dc12380a72546190409881c704b201bc03680dd0416009430086431afe181cab588ed098a3f6438f87c306c225342b190c486c321f4302860103da14cc0d98361073206249ba897c8733)) (q (ReplayFast.packedGroup 6 0xbc67f4719805e1c624dac02f1a5926b60178c6a933f00bc53b4995805e2b024c6c02f191d0b1601782c482bf00bc0af4063805e018a4aec02f133d2566017895c926700bc4994815805e2052429c02f10a5201e01788068f9f00bc3e747ab805e1eaa355c02f0d551e8e01787a28f3b00bc3ce45cd805e17322e5c02f0b95040e01781028a7300bc29c44ab805e12aa215c02f08552526017895887ef00bc1fb43ef805e0fba1eec02f07b9071601781c48a772a2429d8a809273495c25f94e091f300bc148898c82872bdc0a189b291eb04148b048d3aa5a3a5a437cf7f1c52115c7ba486d8bda187430b8db10fb5208e0178af08f7311b403b46c5805e37fc3aa8ea68a9700bc11e8f4e864f0e4c15187c721d2340c2a58327144d152e0178393040e49ec151838f0f8e305484c82b1100e17bc7619432864f00bc0cc87551bfd0a8e3e38327065a1ee40ed9109078e0e3c53882a328a2152a151ca27147a293415189ed00a601ec2e786c51cfa4bfc74747eb88fa53ba3dcd109133629bc4f680ad01361ee4a288a6d094a12cc71847b980f6173c6fd47a98af212a23d2c0231b091dfe0e58a528efb190c0f242f385e6289a3a5c4a3091226f22a5c54b14d9173e0ab8a671292289a2c0c7c30dba00bc37d871f004602ea155c00d05560c12286c02f0b9d12063978a9680e300bc0384475805e23e21a6c02f120e0a741a64411805e185c38b87110c82267c4c18d50875f00bc30c88190ed250e42da865907ee4d421d6c3ad081a101c6ed43ad9fbe104c6ee43aba4ea2ffc23a43a9804603a21b3d4ad08c6167c254433b805e2c6a19ac5810e462104456866f0e950a4e0ae82e10fd6000a142c76f2a7d09ae3be874683e327644eb866d137d06f638d9478836f1204a6a4141847243a205eccc1003b00bc05f80d70182036405e81b718ea096c5ff8f99037a09244da80bb02820d1c00e87e3066230740238b3314a6289c1bc8e64828300bc0db8c750182035c05e8f99037a09244da80bb0bfa17b45ff825b01b206d43dc86e923262eb43b6814120a20cc437a93d11da906f60db8c751f3206ec68d823d037a2f045e341bd8182035c0db8c75017a346c12d80bf01b2399c60e41b781ae533c06c88f5232a10446d4414d805e0a4c0a641af84b62a5c148938282b302cc67c4117a51e27ca067caeb1db9021601180ec805f00bc6618b29019e1c2c04240cf95f63144642802f1986033c6739333197e0b2438d8a34819f321457d8c5105c2184c0178cc3075a0ea427b893907e61ff43fd88250fd2226c66d9313197e03cc96a88d30e162f841238334810b00bc97a8cc2805f4d2c017830f25bd00be1d683a9062e0214642934b061e00bc43681fd035e0eb41d48249245a0fa428686dd2652314467094f51e2a0b549704085a69600bc30d81bd035e1e940269333197e0fa41f58c510a1a141c15f94f50a6621ba03ed30f049100be0178cc7010a21b40fe83ab0f52033c411811717aa21b41d583ad196a306465f81b7067601f45948cc305d628e208bcccb087e42fc66940cf87560ebc06792ed1cf1033e7dc8085810a00bc1d583af198e32d48f0930b19ca09dc60c4085805e02140678cc71652330c98683b3022e21b41428cc7075609ac3bf8a4c822f0eac1d783671429033e125802f1b1d0216335824b005e40d4594866b005e0eac1d683a9198e330c0428cbf062e44d497f877513290216663886d07560eb419d82eb167500be5818ccb18a200dc017808518322f5403e930b197e207c5948cb519ce330c30884ff260a4c32042cccb012e2c24781402f960631441b1886d075a2c9404b8af5005e045c65f81591652330c9b282bf05d62f8404280cf1359056659280971bc9045e66583ab07524c4c9998cdb03e2339c07a8611211e214444d8159022e4b64a68415985c20b646428b29198500be5928c5119962c84672815914464c4c0178cda94472c9404b8de5197e314443683ad1652330c15f8a229653090c9664b2196422c9660c8cc100f92c8604b8bb31bc92c266658455087e3384669876f17352c0e0f18afb836e379257ac0231a8502161d683af07522bd4581808516112506283941891fb187412181e90e3646344a0940d0dc518f631e88fc9527090c9084a05808a4a624d0c0f515f51a9635291908c8f3d04323497da6aa19bc3d890f292f735cc6ca8da08efb1df49f148ab8d5e366a433c60f10ce22ac4bd422d85aa08b4842497b8ce653424a9c5af0b4e526a412c7fd006a0b84412446d836e37aa10cc1d5043107060e0846c8097012c5f640fb836e03ea444c1ed11111cc60db8730874b1f141d2487f8f4225f2381c32b00ed05061c781408a6b1c0c29a40c7818e543a110c1cd1341086e11085f703d617ac549821a819718cc065444b92d6112a189c619062521ee1128ef88cbf197c83f437780862812010c02106ed1fb60ea897a8f5f3d5472f421983d608623c6c1ed18e1064643e8190852b4cfc14a405f8c66017a378c61912a5117630f8d1687771cbc2d783910775106636e950c874b1cb4a4c4165874a1ebc378878c816b02d409f841902ca1fb4431887b08ba1e1443f4b1b914a097a588c25d04c2390c4524499a32a397a240c4810932380a575c1c903962662574c0bb065d2a967d08ee11f0e3dac16b85de8713) (ReplayFast.packedGroup 6 0x110c2778d3910c222142cb873d07e2324c95c8267196d099667482df126a246c32883d10ab21fb42068bef26ca427c61e826519251fb620385588ca324844e7892e8ab3348c4e78c2887a327cc30b942f1236000c49a82df19d217142e08a050ab21fb46128d2f00fe137425b886b10be0f4432886788fdb33a448d89cf0fd9281663089cf181927ce3b1867a8fdb0b7c20987ed17a5273e30884f307a5246e49a90bf1236349c4e78d3d0fda104c5fc49cfa17e24d42038d26800724d485f82df000633a243ac5c10b7e110caa540038b8616fc27b8003185a185c90c8d0b178e305c385808110c221d42a64983982e1cf495c400389ee260c69386170cf64864a17873d0cb22f1c13f84ab0e163554682909f05b2000c68a4983930618441e9498380fe185c2e285c10cf64864a17873d0ca219645e383d10e1612ac4308d0111360b6433b493599d20b7c49a85c30fb221a44c192190cf62f1c32c84ab0f86236c64682d91459260e170898307e608947a949838ff6226c8de84d7180e19ec39e86770e162f1a49ac9352a82303249ac62110d20f9c6238d0b04ce313a441c5c10b7e2fe460084432ab909fe2e085bf04fe115427c888287a710fc69c885b07a521e62038d448d43137469742058d420812001c5c30b7e056c2a688790005099665b82651a1d23863e488da85bf42fc8458ccd11c20b7c06f890d88262f8a16fd08b123624bc67482df09f2139c27f892b122e463c49a42df987a249c0408861110a1f5c44d8ce90cf61cf425b8917121a24ac84f918f113a24d416f86770e1617fa486c5c10b7e10ec2cb48e18dd624c2408c4a906e2175420047ed8c66008c2598ad726a2091c7ec92ae883710f420d47a9844a01dc187819e8d8b3a9c3b086c48da31cfc27786d08f4b168c3d4474f8046460c4f9464b9afe195c4c19438829305241c6818e891312aca0643ff8c9623821d9c063264d04b620b869e818b03140968a0286371a0c24491c6842702f4076412d950620ac10983a7025a0c6c51543a783a62a02096c21310560e9c42288a31502127c0968698842720ac0628a1b04263d6454183b30e9e2114451880307fd1d3e72c938b150e469c4f743b395063d643e483b3039627bc8d38a87063e299c24a8699113e22b44e794ab14fd084e1098a830f4a072c1ff89ef1152469c424874f150d1e961d3884511460ffe4868a74852f01dc4c84213894e07744f840c59056286c10980c484771fb49b54213804608ec14b8db707fe084c30c864511f21adc2e3c40d1ed10ffe6db87a51b66338a14bc71b047a51e4408423b80460a5c11d9182852f0c3c207820f103e1e9211dc30f1096103a062ca1b1056225c06283a9112e20ac50d802307fe031411d8297041e02ec2e393b908fe36fc2068f8e8b8f103c837938718a90a5e05d80c1052e28143d2423b818a008c86c40c587fe031423e823b094e299c541867113de2afc53a440f947e0c44515423b818a0ffc2e380bb0476103a2e3c5c7252235fc01191a9102236dc61e820f04221e9c5f291d919c5171e23e83b10b8e0c545408d7f0c0e46a48d08c3d0ade54345d445c7841e360c54243ff8b8e03041ff93b11667008c9b543ff84222ccc2e380c10762008c9b587ed07fe3e9470d93c69667171c0ea80c112322ccc40882970d16062a599c1d5018224642e380c5041e2cd45d58b33017636f45154b3383aa25b406f8b329757008c9cc45c79756084410781d50182171c48c802326d61fb45fb8211041e46541ff87a718de28aa5d5c0c1004608669b580bb1c3d03161b180c517562ec2062c3b120922ebc1b180c504322ec61bc8381166108660ea80c1043241449b581010dd92ebe1bf837915592eae0608811052e30f43b947a5818220443d2829697533e145434a8f933e26f248ccb83007a010c07244eb804602ec32644e589d6139474484e31d1d234e3bc8a8f0ee11bce10988d28597344437982cb12312de66db8ed91ee600b43098b7903ea3db43fd90a911363fb21a1d0b3068604f45674b9b914a3bb2272c4eb09ca13f47d34b059a564d6c2a941539b7e3e847438ee11f36184c0a9402f805e2c12574c02f15d12c460178b1091fb00bc47e4b83805e2eaa4d1c02f134529460178a50954300bc55045ff805e17fa291c02f0a45229601788a4848300bc12046e3805e1b8a1ccc02f0731039e01780e6897b00bc25e488b805e222a05dc02f017516b601785ac91e700bc47942cd805e0b3233ac02f0ce926160178984811f00bc0474355805e0d521a4c02f06910bf601782fc8be300bc2f84b69805e37ba2dcc02f0b712d7e0178d6a967b00bc6cc4b3b805e384a59bc02f18892cd60178ece869700bc1a5408d805e0232599c02f1c9d0dde01783768d2700bc3494559805e1562227c02f089d2ca60178dfe964b00bc7224b21805e320a58dc02f1b190c4e0178312961300bc72b4aef805e2bba0aac02f02a91bc601786f091cf00bc4734101805e04020bac02f02e91fb601787ec84c700bc1314b03805e3f4a57dc02f19d92bde0178d8a8cc700bc3314af5805e3f72578c02f1ce12bae0178bae92bf00bc4af4ac1805e3312544c02f1dd129de0178cea947300bc6794a23805e308a372c02f0dc928560178d4c93e700bc6da49d9805e347a4ebc02f1b4910060178400937b))) (q (q (ReplayFast.packedGroup 6 0x18c048c4a91261018e498809106e2175c2ea806308010d9e01c85c50b862e741ef8b6c868b170c2df8b8507be2ed216ec5c50b7e2dc2152c0391836115c22a8d6c84ff27149788367167909be01187968103329403f8c9a8073000c66680390c4a0f8c83292d7001e020438d87170e221b5c3318981033d020666690650016000c3128869007202043228635148a3e32040c6250cb60f8c45a8ffb14a100e66668c1b04de335400183e918a6000c2e289db0072135c283807f1ace12e4435885f083e02046b68421197909be0018ccd0c4a0fa460d89db10d20f8c26b826f04fe01fc629427f9a2a09c464d426f994a09c468e411b8c32196c08d93110e2e235c3a8850c84cf1e3c49c426588c2016c40842378b42052c0ec818c8463012428885d71705089e32d82310005046e32d8a51050100e624b8002805f187ca1c86e7050200a632c83f6800700a460d919519d200bc00180392abd014602193d88007000c01cc4130071000e13f802f0052000c67485c10b7e30946998d310e7e0144440811a80a300a46128ce9000634cc0178d310e7e09fc2e085bf00a2046eaa9859a80a333a40018d33005e34c41138d270052309413f8887115e01440f186ef03060f4a028cce90fa224c40018d33005e34c41138d270e7e00e42e285c10b7e31840288d2308c2147c5d08b9f074a2e92028c5c50b8601441e7862b0bca231c36582e105b21c2c6498a931a0100e613f802f0052000c6748039184a34cc6988bef0236089c5728d26844f1104aa3411b807200bc1e8403999d213cc11b827f002e00bc0018ce9044e35b4600826518f2078c6528039040a355404486ef030605ac0bb87791a3a14e43a082dd02362cc2132c003005e35b44988037040a35540448fb710f1089e11b8931000633a4113803704ca300c01d84071a8e2edc01f95431ab2329c112843b1515089e11b8931000633a41338c7d1806078c65383451d72101c6588d091a8e089c16b8bb70bbe10ec6ac426799d224c41528265110200e442b841b080e099c5eb81e317b9099e1338c9b176e325a133c1e3007e319211bcce904fe00bc4988029000630fc61d8bd308a613e4aa68267110200e43e88857181e106c616823718261074137427f87c212dc13f8930896f00a40118bd287c3104c66643d3aaaa324a1e8d55f19d109963088264854b114caa6427f81be2f8a133cce90c2200a40018c3f1876099622984cb2a9900be0178ccc81ff104c2038bf508c218cc048815e805f2434498802f126200a40018ce9187e309407f8c0d006e13fc1028c2d082609fc5e942058836216c9f740ff80520994607802901fe00a467484f304ce30dc0018c3f0c163ae4610870d05ae0a94426885110ae226c20d86cf040a30b2152c02919d200e42798003187e24c49f78c2d04ff101c137cbb71851099e01c8029000630fc67484e7112612dc43382d71842104c75c8bd284cb00a49b280ff88262f4a014c02919d2000c48f8265125603fc492873f04fe21a449740ff81fe245c2778267110e22bc138826f0da222744938ad5125109960148ce90006247c132892f04ea24942098407125a00fc489426581fe245c280826481ff03fc497827510d22492132cdb304ea249207fc0330a1100a66748029054a00cc22b889319ba03fc1528ce90052115c1e883e104ca182c1e98413080e2fe469e803f0ab109962e0855704ca2dec2308505080e31921f0c0330c16115c1f08851110a099c42687d104ea18b21e8cce9005203fc15280330c16115c1f08851110a099c42687d104ea18b4674802901fe0a941e887410066182c22b83e110a2221413383d319aa1e2c2e0819d034a1e042df855704ca2dec5c685d70b56129c5638b8f1386408457683fb0f161e1c2e0878108e21a74529889f253a22b45c89143163d0f46019860b08ae0f8413a8851110a099c42687d10b8216fc1e8862d0aae2dec5c985a9171918b66528597082630022cbc03f004608dc6a2841d195d0f46019860b08ae0f8413a83d31936214444d85970cee1c341e8459785b20f46a958d04854b33341e88029054a21a42acc27519350a966668029054a21a413a8c97081a4c3c5ee43d181fe33a40148ccd0b8a107c43087d7096e0f4413a88691942140489443d1888a171420f8861110a553413a8869194903fe67484d707a203fc27994b529b634c207fc02919d215642798597263203fc26b827519264e0413b8d0e8b2f135c27984f7225231822acd2f309e61a82284c4571125110e2e185bf170910762e285c30c590f462778ce880ff01fc2e285c10886552443a402980060f44699841d00060f446998509005210346a34509800633a427b84ef18fa4c646b6402980060f4469982a51ab200a420ecc030c36000c1e892d71a6500a603f800307a234cc67485c50b82186c014841d10c21f5c44284b71ad212fc2848c7c8053000c30d802919d21704221886907c60f9c6b68ca718fa140417089a11ad1142643a95611ad912fe284956887a3000c674861109e60f4c6ac82df880e351c5db84131805099e22c954c84cb17142e085c316da2dbc25f8b6a8007246c001893505be33a430b826504ce184427983d3187610ec1e88413151a2f4c9b28c0e87a317042df884d10a2215c44280811306165a133c6170b8216fc6128c611a62) (ReplayFast.packedGroup 6 0x2cec47d831716f1034e0318081067a02fc04880a3014a469c3b58aeb03621b74370887d098249a484080d31d7e039a069c1d5240a2bac06987072639034e0d88aeb067a3d0438485170a4e375205fc09100c6020406c809703aa44248d3891913ba034c97e916f067a2c24075876b04c6360430f887d017d034e04881d513ba018c04080d91232028c05280df22121cf40698779269205c457b80d70cfe04bc59a8ae901fe17ac2f685ef269e2bec8d48c95043243a418b88fb033213945bc40ffa212034c03180810146029406c80910ef22bdc0ea891901ae04bc4ee8b35012e0fac89580eb833253940628b1d165e2c541458b0e81af17cc0f481ef07d60664a72893a81a7018c04080df2212207c06981ed0be618143748d1901ae0c5c197803081af21f40f781eb0d8a22fa069c081103e02440ea89dd00c6036405191a725221f0c0698171240606bc81a40d38daa1b6c031808101b207540488919234e063c3aa80bf895225ac1fb409180c6020406c80a3014a469c0c485af164221f433f853d234e4424031808101be06240c285af014a21f405180d9164219fc09781d502e6024405f87530e36207c0b9819f16764a4c1fb40bf95d20f04633853c812321f406c80df187a1d5c3b492fd1d8a3d0419e810515d20b9c4b391a9192a2cec47d8317032e2b7a040c1d5234e008c1b9406380c60ea2039c5af07c901b60c1827a80c701b4052806301ae02fc83293270c9d01b60ea808480c7018c0ea80c3023e03b403686010be607a479e86791295018e0ea91a700c601cc061811f01da25bc036c09102e2062403680c3014602940ea86ed1292040c34681290101024603680c3014602940ea887d08da25b44a481630d1a169c040d0c5121217d498b407f92a644b2039d1a708fd018e07580c308fd00ce3b587650ede0e4419e806300660fc431192fd10d2487c769942f001a201a031d1a713c500ce4778ee118ae3f52017c49b135e2c8ca798b12800700bc0018be2805f00cc02d802f0076008c039403380663342001c4130006333201fc6330c8900a6014876b007e21f44b3402998e616d4014403f94a21d441fb402992ce18649a880290c1100e630c942f1e82098c1fb93508067000c0198407125d00ce019802321264e4401740338006101c2068bee8007000c3129081005f00bc2038038805f00cc498803f0122175c03180391836000c07f826518ca13d403f859d0b3e00bc53384571a8d01fe01c8033126200fc04885d701fe099460d800304fe115c1d78d46807f00cc0318931007200fc203841318ca2edc5eb403f983600e403f8457012200fc069808114cd034e60d803900fe115c048926314a6018c2e18587170e08dc1188ac4810317041338a6a80ff00cc04889310072000c16f865b0502046c70a8016807f018c03f80388067018c01c8033007e01fe27a84ed18f100fe60d8033044e034c69c8857109a21743e9806300722a34203841300fe311c632803f17ad01fe03f80810b2e220a069c033044e018c01c8c1b0b8216fc6aa8c6904a205742cc888510a22a342038413193634f401f88828067024413c859f0b3a15bc031803901a600cc27a8c528067306c01c843f0066000c35e878b0f0e08145c0874516fd034e04882790b3e16740318237126215bc01c8c1b00061af41fd87870b8a06740d2878118d209441528d5908ae2b0c5b58b8102b6129c3a481f1119a104c06942a5812209e42cf859d005e000a13ccc1b007209e413fc091126200e41fd878b0b8a17040ce81a50f022dbc2538b8f1386104c890425180c600e427a8c688123544c2df8a6d126212a460d803908ae0944498800304fe10942308819012109fe60d803904f3115c21f8003075e3562128c2510b7e29b2128c003044e06c4152423198360fec3c5815b08e102462038d4680c724c404884a904a202440318279044e000c60d8039087e115c6ac876918fe16ec1188345030e21f430f8cef06320fe45514279812216fc47f82518462024403180030b8616fc288850b044e15942b387990366495c5c242318122018c00185c10b7e08c42888227171908c62e085bf01222eec01c83df1719024603180030b820244288850b044e29ac2e1869f0aca099c3c78231170d089e01c8c1b087e11546aa409180c600e460d8003012210fc22b84551ab235543b4802e812302441d1806300f622cca5140918b8229aa031c2270122018c001873b22aa01ea113c063044e0a942e285bf16e224c42318063044e0a94048800304a24b442b083f70a8d0946498846100c6089c15284430b8216fc29785310f3206cc2b48a908123018c11382a51262000c2e085bf0a160244128827908c214bc2988799036615a45c642799262018c11382a50006142c04882dd04a317142e0825108c22dbc133c8f10f22099a128c52f1dee14c2048c3fb0f16170c2219263170e161c5a692b304621e3c9ba80908463498c2e18b4d07f61e2c8aa80918e6a2ad42384063800624c4031846301221754355851104fd0246001851100720d14498806308c2118c00182790a2200e460d82ef13a61e443cc8e2b073221f404884570a8d024649884630072000c2e085bf1ad2186426d8251084a2eea031c0910006144413c806312620d9c83b82ef13a614c435492cf1c5606ec1188b9480c7)) (q (ReplayFast.packedGroup 6 0x188c00840919ef23e7c13b8e30808b01145f992fd19e2243c3b9906c80cf3de47708bfd04e64be45f98f9f0122019a069c5a726b644bc347403380c6469c01993a914ee06043ad87670b4e469c254912f249215e43cf852d01a500ce3b78189030e0e441b185af0b4e15bc01780632212469c92389cd0d1e00cc6d98e0913aa01c67d08e8705b23daa019c063234e27343b78189181100be03191a702060e440388033248e273401740cd835a4fc414e408180c64512017c02f019a0354604407180c6040c0178391019a03548d3803318120ae44e6403382060204884833100c60e4406a8071234e00cc0cc8b9905f20bdc2998e4714ee05d423584ae8067020451a91a71f8900be081839101aa02040389109234e1d943ac802f0f4219d40cc83310e0e2552017c063234e12cc08180cd15821a0403191090ede19ac1b191a70fb200cc447802e82070334038819301aa018c8d3914513c62ff203fc07f29c903360828391023e2e6408d8103031245ac06a808100e2018c8d3873d02ae04a409580cd095e2e640dd84690a6e14f2066cb9909ca019c34d85bd1e5603349768be9088e19f2094c08318bd047e08d808300c6317c06a8071033204140c481030082089403191a7093612cc7708f9d1d0e3e1c27d8f9e8237041406a808100e244248d38af7066204dc17b8936820b040c3bc93d701aa02040389109234e0cc41ea82e712a60d62081c0d5010201c48d3810502061d9424690b4820b018c06a8071234e1cf40ab85a70b5e2fcc19e84d30dd6278c033410380c603540388041044a469c08182f122ea2574990848d180e5394375849b0d0e03fa081c08100c6442403891a70e7a055c3ac817d02060f740758c5f05fe1eaa081c7d900c601c48d3873d02ae03aa07fcfa11d0e3e1c5458ee081d71bac57989e301c73d7c7d08e8708463e1a06ac24300810206020808100c6005c32186410e2a50bc21540818082018c00b82470c86190438a8b5f0b5e45141f194cc80e301c40208063002e02043ba86430c821c540c38b5e810301c4036808102d21f6a040c1e300e2061c9a48179072201b472f8bc7162101c602080710eb23124321942f095501c6038804118921f0c1958081017f257490c405780ae4952040c2f10df616bc0bd816f268224ca038d541217e469c03189e3096606ec39883f100820894023818717f9011e9348063234e10d481f80331f0e3b847ce85710bbd01067a980412186442403681c700e205e40c393491cbe0cbc19b8d0d0f862e6c17d804680e7536c1ad4071808201b486187da8083071c039854b01024424197812300e60bec19b87150f86010403180ff173617ec0384081a2120cbc0918073017e0bd419b870b05d201dc020873d02ae06040be80d51ae2152c52b8c111e5e19dc35288b11dae0a4c7124073a2120cdc091804100e606040be80e30f864d243b880471cbd01ce8848337065e01041c8871500e60c345cc908912fe1f0c03b8123010203fc3cd87290eb6412c31b8aef01d503fe3b883dd03122f6a040d10901c60102039d109066e1f0c1978081024644241978137026606ec0d583370f8601dc020839101fe06ec973807281ff16bc49e851926920b12039c0731cbe03ae8ec899080e74e0c005808726da01cc4c840719cbe01c457b89e10811038e3ac94c909560cda06bc28f1319034e1c888a5051e36ac0ba8770817f066417a8c26808f1e646a481c10539010602380412212386418b87c301033f0490c40418082011c8dc848d010202fc8b7939b145502fe040856f00ee442462582f1008e1f0c4ae8c070a3d020602080472372442404085af1ede3df419b8cc907762012040c06317e601dc02391b92212469c8b78081017e3e242098dc2817f169c048c33d09a502068b7848d225a126c58c4041808e46e42469109234e064c4758abb0ade16bc9ad8a2700821884685404192f210e4020847d09fe2c62023d1090ee602040238639053a41b43ed886921da07dc582800b0bda038c1308e9507964142023c0810ef2169c3b993d700c644248d393790156011c5f990e907821dcc81a80910f86120464840918ef215bc246849b13f20c8458c912d049e134a040c08121d240d484b8f05281902063ef92230fb5019e7708e8710e63e82031c0630102036405180df03aa442405f80d7103e1b74048818302d60fbc43e8e4b06ee267c0338a9e812302fc06b86d90dba034c04880630102036405180a503aa44245fd8b0901d60cc419b80ff038a2bdc0a2887d2406392c10a8ac881ff02fc06b86dd012228e48a440eb80c6020405f80d70dc21b7406f819f103e037ca7440d781a602fc04880630102036405180a501be07548848779269201b41c8817115ee03ac06b8cdf225643a48d485eb192a4dea075d34901b2037c05d8ae913460bdc0978d0d0f863cf4396820281af020403180d901a602443bc8af702e20e44036934922d6028c05280df03aa44248d380d70bee17f42f78605269e2d7c33f812f235244d443d8b3516760b2c57140d78102018c06f80d7033d039e01a820881af020405180d3014a018c06c81d500da02fc06f9447232a2cda069c0bf09ae024403180812212469c39e8c3d25fa3d0419e80d3211612a4897851f01b2028c05280df03aa060c0b580e710fa32540978ae91566) (q (ReplayFast.packedGroup 6 0x3b9471a82c903063a32036c01100821b7402280332212469c40f8869149634ac028806d00220114020881f0dc221a469588bb0dba44240dc832480db0cc4383933680cf2e5c252831d1465000e001816480a31d843aa83dc808f2f947b78f711db23d9c0c184531de2177a020c047008a00cc0088041103e189c4349061149634ac00687610eaa1aac1ee86e90df6316c05b8a668083011c02280330022014403380870082064a033c00b0022397c81a8be902fa0224041876123be49a44af8da9016e15cc533405180660044028903500831d843aa804080a30144019801100c6005c13085f50626489a028c045006600448849051240e0e4435689dd1a0e021c3e1922704be033491e91351d3d011e02280330022442497d8ad9008e0144913805704c2097c06689dc80af397c0c1903480a3004403180170f861b6c38987190d5a131c3aa9034808f004497d806300664d0400b9255049218d418989a8808b00cc008875f0ea616bc020403380c6469c02284af0066011c9e580450022018c00b9109234e014469580570dba25940dc9455099254ac72f40579a56273460492fb29d6299a028c033008e4f2c008806310d244a400b896528aa397a019c0110c321e6c3c980330dba1f3a019c011008e011403191a723ee12bc4b98183012e0d8c00880632212469c0198bf328b249a45a380b7091e2dac5a58b7d0f8226fa023c0110c32018c00b91090eda011c40f817f030a40d40088063002e50d4330818b109e2582023c76d0c5e18643d087db0fbe090c11c86611d2a1ccc0379134808b004403180170c3225d4a18404187ee2c92019c0331f3e3ad47d4403380663e1c2268f88806711245a7402f9d063a1421e8e8c802301140f18033008a06140c38011008e014402b85fd005e0974475402f8bfa011407e803302de05ec008802f0082481c156833b28a62cea02bc185030e16bc62b87db240e2b6493740519b8e1f6a023c047006601140b7817b030a061c2d78011005e0104028805720a2425459d8853037620544754057a112415a028c047006601142d780110bfa1ca437f86bb00a2481c56c825e80a342249274047806601140c281870b4e00448ae89530bfa17bc828825d23e623aa022c0330b5e169c2b78011005e018c8d380450ede0cf4779849b008e01444a984d31cc22fcc2598aa880a346f48964047965e286c58e89b3165a027c82f4045808a00cc031802f234e45144f18070808b00cc022818906c6018c884856f234e126c4ea85af00c645148948f26808b00bc00880330b5e01144368ef3206a1f6c0b99039193a01fc51540458c3a00cc2d78db3005e3bcc8958a27160a1f7a019c047006600bc0318011184e011402891e1234e015c845849b09662f7a02bc047006600bc03180112212309c022805129ca015c5cc905d02562cac824814280af00cc0318047005e309c8d3873d02ae126c25980e2808b011c019802f0082018c00b91a70ef201141c88c2700ae019c5cc8ef480cf00bc023803300c600443bc8c2707220d8c82e84e50a32138202bc063002e01043bc8391008a015c12a82b280af011c019802f00c6442400b8041184e011439e8157226a3dbc7b98ed91cfe3d7430984fd01cd011e019802f0082018c00b91090e7a055c02380570ef20114434839114825394033851f0629019e7b38f731cfe108c7ae405790d200440198051008e00bc0319109234e4bf452083331e2a272c24f84b31da50126311912b0325011e0198011008e21a40248051a40e0e449388192809300cc0238623005e018c00b92fd243e4db400680490256014415b85fd193228ea028d4e517822a14199404997324254184824d0e02196c024404780660044017804100c6005c3bc916b008a21a41c88d3f1982011a024d26909a9011ea72936d09922a1428e83088067078c023803300da018c8d384af139a3022023c0330ef2011c01e817902da018c00b80491d422e2a024c0570389011e0198779072201b40318017008200bc02280112212011c02488691a7e34ac0dc84c88093002c8328d2b03722f92023c0330ef20e448b58011005e0104023804900cd011e0bc816d010247cc0288047167502062f585ef26f6315c182879c80cf0044019877922d60e44036934904b61eba023cbf1060900ce02387590eca00cc0318017234e185c28689d7285e2b0447986fb0dee196c259844a80a305e40b6852326ce2cea023c3cd0066018c02380510c2e18cc1a98c4880a311e42398051207d011e0318ad28067018c00891a70066481c1c883f124e212c44e68bfc806700448f08063234e12bc4e683f11616060c5ef4011802200bc02080330f421e4c9a4868b079a020402392351096083c2928eff060d011e019802f0d22018c88491a71afe44d49d480668067011c01940818e5e4872023c011005e010491b820f22d60bc41c88298806700bc0319109234e00cc1c88047226a545c2588067939a3daa023c033072200440208063002e011456082990df6009c7d2953107220a640088041044a018c8d3873d02ae08e43c6861720da06d40d68047031a318c0754047a34e018c4f184b303060f9c02340458f86158a019c0110ef23d040088779008214ac9a840118102034c83780330b5e169c03191a70e7a055c4e68067008a02447a0833d07e2) (ReplayFast.packedGroup 6 0x2e6c8364111844a071a073c22500ee067c112917300261f2c1de8111071a04dc0a181b501ce04ca0a1c22500260ef4445413782a25194547411180260ef411291730f960a5408881338e360662088c22500260ef43e5811102da222a088c29522e607ac1ce856d022206642e4952882231c4c02886d50db62582073c5c916ee26f4776821a8027004c3f787cb078e076c0d69189044a048c780822501ce54a498d87da81cf40d46e587da80271f2c1e381db0352462400985f9229647bc62182810fbd004e1128077024604443e58013104620d439b872f0f6e0a043ed4013844a004c3f781230f960f1c0d4879b0cc20d7407394351e02029a073c7cb078e06ac0d4879b06ba42a44078225080a38741128296802704443f781230f960f1c0ed81a92312004c00a931b02661e6c1ae82b50bde039c3ed413380ee1f2c41188351fd5044609187cb078e076c0d4918900ee54a40098015263617e4819882302221f6a032c065071e04cc8978135843a26d41a88bd08267199c71d834f151d04c69d583c9096104ae72f8af7206904a60ea920510fa392c0c9811d0321047e50f8a13142d046e39e867b0cde27b41c58eba821319bc72a41058f62041445c826b0e1e232c3c494ba820b1ec445088c913bd040e9aa8387221a4a2a075d365033d039e32394490955038e61e91a881bb138c83340d5819a02f401187f90951034e03d81d51231033605e802328ee387406981bd1a32387425486890199034e0118e1d28ee1e4c3d080bb0e3d02f60ee87930046177406994771c3a02f44ed80ba81a71e4c0ee85dd094e18bc0118991280a264414d815f02e617a2066c62f0f2651dc3be9128817b53d44ed8d7e816f289c3388a328163154c32f8f26813f12842788e8281232b24197403b807601d2047c7990df62612045cd7b1ae609cc6bc405580aa11ea044c54914cd020e1cf87da81033b7c7c882751c5901fe6138f671db23dcc0988e7e80df3e7c7708273181230d47bc406da9362ae2024c619008e01bc02486af0e5e43c458382b7003647c4040404980da01243e181dd03562efc322404980de011c03f808300920202041c07f00de01b402380dd0fb501fe03f8b0d103e03a203fc04700de020c3bb88fd00fe020c03681a903562a24024c0470fc61abc0f7871b16524bc428683310092253c33083dc810701b40d481ab13b201bc02387db008e1f8c3e18243066d01fe0378047010101be03681a9008e1abc0f7875d0ea230f41af89670ce901b602386af00fe01bc3ae8751187a01b42278ec70cf101be03786af00fe011c3f1801101022ffc04181bb011602f463a88151a0e154c58191f306620be40a6875f02c227b2041c08f2011020681a912b0fbd01fe58380c10e0901be95f8869008e1f6a036c1ef12d6030c1aa404985f20c0c1244047808e1db43aa876b009210643b087950db601bc036807f2072397a03fc76d0eaa1dac0248419008e1d843ca86af0db607bc4b0807f02122e6426880b109a501fe3aa876b0092011c03786db0ec21e5403681ef0d5e25ac09a8da9080e2faa037c0490db61d843aa80470f2a1abc0f7896b0eda1dac20c8db303ee418445d832b001218ec0028de280db1abc1a38af900362222023c0490db61db43aa876b08321abc15a800d07d64bfc3b090a92726203c1c7904706c602dc023917b018a068c29d82bb093e32ea023c76d0eaa1dac024841921521abc9c9880f25fe1b6c15a800d07d607ec3b08015130a0d1c023855e8093012497f86af056a00340fd838f068e1db43b5806d0dd22f6419891352102381a036c04925fe1abc15a800d03f60e3c1a3876d2152411c3b0876b0dc218940368cd7008d01b605b83150662381a024c61900de1dac0368049008e1db435786e91a0e5232037c6270ec21d543e7406d80da1db43b08eaa80db1c1ca3c805080cf27dc4f5831d13cd018e2e38db680931abc02482b7001a0d02024c04710d20d1c72f4047802202b2022c32b049100c6141889712c100468848011006201dc0cf871b066d010637d842a806739a474682731d0100c600880310ed21dac01992fb009100ce00880310c3e1dac3b48063002e00cc0c988eb0cba01043579047199e18bc22e404180621974008876b0ea21d74031801720a23984130804107ba259456c40418cba187c3d086a90de6333a019c01100621dac03191a70066010402193d9008e29ec5f98731037604e4575852d0f4211ec2578044808f0044018861f0ea21d7457586fd0f9d01164e68b0a808300cc00880310c3e1dac3b48063234e321ca1781b10dd631645854033802200c430f875d00c6005c402865d20a21abc1664031802244248d3803300821b740188051008a25549ed807f06f21b347bf404580da0044019803100a2010436e86e12212011474f9135249a482431f8644808b010400886dd0dc2442419881371aca1912018c06d0022010436e86d909ae0114019822500c644248d3879124061ab403780670e0e44d41598be5006231740234067a34e442403180110066011402086dd00da480c3c886ad00de0d8c0e893db054201fc8d688470fc202045038067226a0cfc04c815903f22d846eb40818d9a3dc2037c7990f220cc433a870712aa4f6c150806f266d01fe5308a5c80e33d8477282c91d1901be338809f1ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c274919510d20b4c6d68d0b1c79012e2d785a30b521d8c3b787691afe236c02584b3078a008c29f8a0106fe32ca025c0cb0815010606a84b2805b16a48de876f234e1da441788e1005a02b419e84cd024e0284713402d8ed21d5c3b7887d067a259c2d491bd0f86256437d882f0f2a077404684770f46008c217402982924d4200ac029005a186400a86350faa006c00681eb0c8a1c4409b9295011d00a6014802d0c320054a948635044600340f5864507d61c5c38886d711f2141c36f804112ba198c4b081b50cd2042c6b792fe805b00543d39529044a00b473f80f1184e3b649748f72805b135c00683e51ff900a6030907b005208fc01692e700c500b6014907b010608fc11280cd005a39fc0258db700fa10342948f68819b08e40754083a0f623dc0418062805b41ec016836b033d023e973842e805b08fc11c8225009641ec31a8db71db200b4671861b07d2536c25f86451ee6143c7b6870b0c263dbc0fa92db01b901f676c8f6d25d63dca025c0290472012c83d81b3035608fc1808b3b00c206ec0808e7b056236ec1a3878d1d3d012e014807d20f608e411f80831de203e4025842e8107186403086350c8a4b9ca829089026d01f683d802904723502014c0770051010630c88f90dae00c48364029a0f6067a007c59d04cd002e02080830792010430d92d710d2003c42a88fb0015003e0a180830f92186c1f1804120c6003c96b91950c8207942fe80cd00fa00a40ee917b204e1d3c4ed8a088053186c831800f0082050c04187c907c619040f285fd019a01f400484ad0052181c38f81390f2a023c8b2877b044500a630d9063001e01040a180830f920f8c32081e50bfa03340148869232a1b741fb8d6f072e1f6a066c61b20c6003c0668b5280fb0104434807c814f0274964400b8082186c96b83e30286020c3e492ab20c6003c0058e1d1da23e6442a8977255e4ac44ed8b8929ea2d0c1c481a9035606b451d847b062e10c44a8826c8107050c020861b20c6003c00584b3095203540418ed11f32215407b8977014e10c20a8c7c31279029e1f1886925ae4a0c2aa4083828612cc95186410952030c06a80290c36418c007800907c621a496b919502a244bc5b093af26d61bc40418501101e100c3cf80f70f4a10948b28977014e130a041d063001621a41b0808282a312a425980d50286190430d90630012054420180f717fe00a48ca92d710d20f5c2068ba682a3050c25980290c360f8c43492d707ce465437d858102a214049d7853282a312cc9518083029b30bc0c94149a9f219320a2c7bb0f6a2f3a0a1c143008301048ca802910d2186c322862f2a4e180c831800b0bea0d5a020c71b008200a430d83e310d24b5c8ca814501760cb425992ab0105051630d8de90052418c0058869232a38747cc860306ad0486a9989f88083186c831800f00120484319900b25ce010432241218052186c434919502421c6c322862f0c6201443ed4121828a186c1f19063001600a4090864509d605240a685f5086212b46ae8574829b186c831800b0c8a17d4218802910d24654254877b06ad05261d284b282431f0c2558121127a1cac21841458052186c1f180cd275a12ca090c121104223047d984ac805300a405fc0bf0b9900a60a2861b20c6003c19e896707c600a4006867b0286181c9588ebd0f8600442868977199e196c15a812128a23a6446081a911c5051630d9063001e0cf44b380090c664b9c32286fb085619ea05fcc490f861c5405f414390d2186c96b94fa827312cc25692af0f9244bc37e84b4826f4c9447c8dba823f047ca448a9b10123c5a09ac01100f504ce7f38336820f0b5c57040e7802219ea072cba3205213748174081893a120c4d24027804e0922027c801103630140274065836a0a32014c0290db2445a009c1d70291001e112801300ca044438a81350f96001c0e081230e36020424c80e48103089409180e709320202073c0d91cbd039611280772999001e03282250026044438d8715077a039c00380e5020e035409a8080820f1f2c1a681b30f3601dc4ca899081cb089400981110e2a039456084bc81cb004c032829d044a01dc4118d4902221c6c00380e7044a01dc09183bd010203942d681428103089403b81231bb23b242798e5f274e30d41fe4007a0ca089403b80130222048c38d83bd0f96041c2ee909f02663b448ca91290a02020420680068267004c0328111044a01dc38a80090016041c09983bd0f96177484f81231d92104ca674133844a01dc49f81331c3a492414d4107801a002c00480e700ca089403b80130222048c38d8715077a1f2c09b80e5014a041c8ca8e0b1e02050c1a68af11e3606bc7008eed02720e3c141855b0189050e1128077037e25140cc8cfb299e08a405b8ee4826f12cc0734135897a53245604133a8c224fa073c065044a01dc009811102461c6c1de80ed0bc2435c112807702460ef40df849b128a105466c406581ce004c11280770f9645cc08883bd026a019409b81330f360a444de8a8f164e00249dd819527522f7a099c2250f96004c08883bd026a222c09984aa826f08943e5801302220ef409b80e70bba427c0a2822520b61c9c0a141458bba00444ad875b159605544de41439f2225c42038f8a80cb04d482d80651f4904d609a80110ad904ce0da81b30f36) (ReplayFast.packedGroup 6 0x29c40dc870f0f121fac5d6407581c6294c5378a2706f203c48d389ed235e211c3f9877f120a299c03d85cf24763a04535876d008e0e5434f873917fe199c03a808881e33c6436e88de81db211445187bf2575038e0768f1901c627fc15183c881db038c4ff8a6f2546266c25192a3285203aa071c0e30fc6444c7e380eb89660002071c11101c60ca400340e3944e07cc1c989ed02220ef41128077064e0e3c091822524ce266c7e885f11cbd03765588d5e80ab01ec02a40cd98ae1b0a007c37f013609f2001c00f14d62084539872323d2000c4f68a3d24f249345e19209042e085460540cb80160002045c08b12f609d41388dde81430e5c0088394811f008c056408d8962273400040858cc2199425540839a82041c7598ee680eb1f0c3aa86db10e101be37e8643085501a611e80bb0e3626a41988d2100924a9a031c9e3000101864468eaf09ee406a02dc6070c820c4a02ac5cf1d01011688980450965013e3a58b730916271a026c01d0791011600e89c0807f43a440f8240803b54ac00e403b8cda1ec4360803f117a1a543c1803a807f1b043c48785116e3bba01dd10d0e8d00de09e9250803b00dc00e864c806f076c00e803700760ca43e58007078e036c711871b13f500ee00e8077006e30f40ed87db275e06545cd890709122c6a00ec03b075200ec01b8c3d03b60074042403b9d720cb405d803b0fc609548c9403b81760cb41df803e806f076c0118037206a397c1df801d01da00ec05d832d007f035451c86e48077193401b802303b6397c00e80ed0652001c81a85ad13f20efc38d819901aa0d5201bc0231e0202ec196847512221f8a01ac05b00a9000601b8001261e36fa000c03f009e3a1c01d8f6b006a3e8401b862500d2511c00086af008a092431a8609009a3e6c2838625128230cc5cc88e7008e0782026c069007e00ec02282490c6a3dac0278ee1288e3a1c01a8fa109be03d4116860f1f3e10449a84045806a3e8401b804d03f500fe01b930f033e00ee01b930f1b7e00d47d0871b0c4a103401f403780c63b8401a8fa10c3253340278e871f0e00dc75880611ed6307c01d87e7022a468c0798f9b1ebe42a42168fff098a14a44c4830a80771fec04188d8806b0114a668ae7006a01147c3804f1d0e01bc27b86bd01fe104c6df842d0046091c01d8f2716d2223a01ac0451f0e01bc7708613009e3a1c170803509ee1af47b5870d082636fc03a8aa507e608ac3fe87fb085a1fa443b889b098a554433b8521070620a42a64075808a3e1c2098ae71b7d0116987806f1dc2184c0278e8705c21af40228f6b14b24bbc38689f90ff6054c0008831129a42a2022c04f1d0e01bc7708dbf0c36184c17084f700ea435c20683f3210a3e3c41280f30c663e6c7af86452152508c0228f9880eb08f403a870b148501d60278e8700de3b8430982e1006a13dc0d08f9b0d723d7c0798efb25a901be4348063a6ca5332027c03d10d2033201ec0631f3600f426d84d900de3e1a01ec0631f363b840278f9d011e3dac05080cb1f421a8c309870d011a1b3c6df88b1007a008c98787ff1f0e2364216822500e9032e06580cd9f0e101c7c7841304de36fa065c04f1f3a144430c956881430b5c15e82cf1f423d7c7bc86190a2222aa047ceb9299a013c037d3191f39013e98f804f00dd00fe01f8f8e80df4c7ca668f6b011e4c7c0318ee100de0af47af90472112082a037c02300de42fc0478619263e3e1c2b78ee10d0e020c2ef408f9dc24c7c7c3856f00c63e6c7d086a3011e3dac16b870d011a15446df888f0d0e00f401193d8811f3ae498f94cc811b184c16b870d25ba251a031c98f299a008c0314083844a21547664063a99a1e5c21640619f0e3ae42098dbe809f3ae4a66402b8c3a00fa000cf5f057e03cc0868225009e3b840008f870c2a3ac48424001861e013c30d80011e6618d47708dbf1ebe0afc079822500560ba4030908509ee3e842068f8f026e53ea030cf5f00023ccc0f58dbf009e0c3c31a802b05d23b8430786131f3e3e84208867b090e44d2015cee100560afc079822504023e8403081f5298a178c7cf82a7075e20747ce87e909e2457a030c61b044a1fec41883230e161912027c00104723cca000cf5f057e0c3c079822503fa0bac0008dbf049200ac02787e5022a135c6d994cc80033d7c17582bf01e608941228ee1006a08047d08001245a141c7cd86a721fe468a000c2eb057e03cc0868f8711b21fdc3fe880110361fa415385e5041a3ac4000402d805a018414291350ede21f419e896712b21bec031807d8c464884830800910d2378a031c76f0096004405686171a1623aa030c6170ec619e47e085fe80bf2a9c57e822f15fd012e3ab876f0ec61da4025802d078a236c6bf87950e3e1bdc0118011187a1dbc3b1856f11ea272c02f85a927ea46f4237836d0759017e78a8a010a7e127c5ab404b805a00443b783c50ec61da490c865712ba012c2d4882f27ea46f489a807b150a038c38385b92259012e90c876312ba195c01680110ede0f1470b80e3023e3942020c07b26ba39fa016c7630eae00b430b87ce805b1dbc2b7804b00be11f401684b300820f144ac86fb14020e8429d405f8ed235fc02591bd0ec61d5c28686170ede21f44ac89ad0df6196c02f840a80971d8c3ab850d0c2e1dbc3b485a90096)) (q (ReplayFast.packedGroup 6 0x38e25680e30001023e05a8f53048e19ec3e2808f005a1762047c0b51ea6008c00b824701ca312433d86171e822bd47ec8d0b217e091404784ad08f606b4a7a909f11d5039630b862f0c9650c2027c04f0001023e04780b50046469c0ec8281154253d45e340b58046278c05a800081c7328c02740df8c66264201acbff28c200d206bcd7d09fe368a066c207144503263199350818318c49a840ab8d0a52f203bc57d1075004e320806e801f0b2c00782d7002501ce4f28a1a80af2b7421b8ff508663fa2021c01d2a21009669086310c5e0142010c0110cf6010c01080ab03c6060c04390348043015c010818310fa05ac0bb8043014600fc4ec80df0176039c07c812f208e00944cf871b0662032423340578042060c43e816b0086015c03989d9025e37f403b8091800e0cba03bc0db065d01ce3a18057830a008402b80a3066e498c259405781464aa4259402182ee3ae403980110002010c462818302ee061401092051d4a21f402b8377139a3a4c1d58a0d2069015e00880870cf6015a039c0e700e9008606080210306007a010c177008603340608715008605dc0398077030621f43d5809125c64d041978021043e035c31e94db0c9d024638a92290c6a0242066c1bb170501ce060871b15b2060c43e80730f7202ea039c0c100864b8c0928df50306078c9148ea5030a0334039869b0586174429d407380864b8c0c28072819b010c971818303c648a40c282c701ca28aa060c04325c63a9441e8ea50a7a060c0218e6f13a100de1b7803680db140c03640b5804612ca032c48500c9026e3df8144812f1b740a8401b80360aaa044c2af07b901962bf80b4808b1864371401385820b64735400f9d1e3d8c15f82ca8007003c5398a6f0cde026c0098a53000629b4071926b108a228c34c8a6e8027000c536800f14e629bc33780451336030450c80890026025c90b912f14c9004e044800314da003c5398a6f008a266c8e889ed03ae19bc0098a4d06ea1c9486482892382299c983856f0296033451380c114323f1c33d8905031a019408e81c501e239b4097899f147a0a7c7e140f1920a000c5368045133629bc0078a73002629341ba91c114ce19bc39290c90ade47444f680c1143201940448289028e105c213828714c902260018a6d001e29cc5378045133647444f6866f002629341ba8725219215bc144814b144e030450c81d70cf6451c8db87990f1e1e6c0448a9713fe06340f990c31dc9004e0608a19000629b40078a7314de01144cd91d113da2414079825701e215bc2c280131cea299c53d8e6c81e3000c536800f14e629bc02280f1133503ce0018a6d001e29cc5378045133647444f6880d051203c64728a268183000c536800f14e629bc022899b23a227b47e3866f0d0a204c46882ed049629344068288808b003c5398a6f0cde19ec0018a6d008a4a8c04d80f113da289c1c38f7f071a293417988d1247e2862022c00f14e629bc337867b13fe03d44f687a9008a030403b8a271ee24dac0f9803f1dc9011607a89ed0136003c5398a6f14322344526838d008a03d44f6809b001e29cc5378a1911a229341c6866f0cf603cc7fb40f5801e29cc537800314da026c078c38b039a163433781ff0f0a1eca04dc00314da127c537405580aa27b2044c00f247e4a7482c82f280eb084c074400380060224537800f14e619bc0018a6700ea27b41c585930136294c3bf94b90f0a042204dc00f14e6000c533807513da164c1c5809b14de19bc0ef80f1113e22b43a686c9144d03c6537800f14e619bc3d88a470d2e11f42518685133627c450c407594de026c4ff800f14e619bc0018a670f6201d45298a270d9203c444f8a470d2e11f425186851336460450c40f1801e29cc1c38a6f0cde202c45695070e9a209c04b856f0e4a39d4526409b8136077c94e80f1001e29cc079c387144d03c65378a71001e29cc0018a670d7e026c33782e50209026e0078a7314de000c529811b011201d60ec87c923ce003c539838114de19bc33d800300ea266c4018a650d064d54a5e91290046229c0cd886508be0fb46c44075801e29cc1ff8a6e8007003c5398a6f00ea000c4cd809b07fe294a04dc7cd013642c44f6409b8006266c537800f14e6055c337809b24b5000e07884a70006294c3e6801d0261000e53780f1094e299434180750762038c07989ed255629c42a194ef14d222a4451884917ce0c3c7a68e511882000a079c0e314de03c42538a650d0601d423840f180ea0002071c00f14e60df4513407594de11f4251899b009a294c03a927913d901d623e8a6f0946266c0ee800f14e647a41c1833514d616742ed400f81c6294c53780f1234e27b49c588451146003c2d487c500ea2eb423e86990cd6234a078c00f01c6294c5378a6d093e00444f68b570aee3c647758a6b0df629f2007c8df14ce01d40718a5314de469c4f6837f01e215bc2bd8a6b074a19ac18d8a65001e129c710400f94de038c52989ed06fe0c6c532938b108a228c420880b0f7e266c251800f112a092c8978a1881e3038c5298a6f234e27b49c5884706fe03c44cd84a30136432a078d1a713da0774078813f159629aa078c0e314a629bc8d389ed2716211c3f9877f14ce15ac51340758d7a29bc0718a530f7e289c1bc80f1234e27b48d78843108a22e445180750dba) (ReplayFast.packedGroup 6 0x6c026800b1e324f2485a867106f2017c8298f7080bf4a4436c86e1123a25ac5ac88cf28ea48cc383908908c201b402882e280330024254803f0036010c23e830f06620cdc01e80191e324a449e490b516b2394c08b8671076e29f41bc8b4100bd0066348801880c30dfc033405b80f639fc02cd45b150100fe021800914ba00fc0014045826a006a01fc04314be002423e803d28fa27ac2c58044807b004400d403b80122a5200dc003003628dc00d800908fa00ec1c08cf5146100ee00d80431449006e01d804d003600f43398f70807b2a7400d803b009a0f6200dc043001211f400d8e5d00c20c441bc831f141e2a6454e8a492342250c02d803c8037010c004802308fa006c0378a5f12021ea44fe803f0d021a0c3428a55142e030c14e82110476280201fca5d0b120e1c887810312fa296c364872110564ddc500401b870e19cc01d8043001211f43da8cf516ba3c5450389150dfa4d9c54a803f26aa443ca5e88a7113e2a440cd947d10ca22b4a058a810b4a04a41cb869f0036105c72591b5029a29e4736846308c2031a01fc6810d0a006450e403b801200ec077804d0016008c6b0403b80b2010c363804d001200fc2c78fa90086016401f8009057601bc01d80690086002415d85b1009a002c01193af1ff2154a01fc05900de018c2d2803e80df010c363804d073e2aac7bf403f80c6010c02c8009140200242db804d001600fc2a98069808603649ef80a501462c8443e867e807f00242db8043009a32b403493df007e40d2034c4651665018e02180590d8e013403085891f5101860218a6280b30c3c23e8923250a0c3c23e892303a61ad454e403b863e008c02189a30dce1af41988337061e002423e805900c200ec1c0809b076a21044568b750e9a1d1c03b8bc90b2a1c8456d937727b500ee18780230086268c19b83310dce0164030800908fa2c5c5b18b65070e00ea030c47d1246010c0048cb880b30164021800908fa2f345b38b3906f22d040898b0100b71a0400c40598086002423e8a6307420a2491985408087010c32680092522008c01280590c3218749d587930f1e02a44e081db0016002402d83730b5a147c2d68023004a002c0048189106e156c0138dd480b7008c01280590c3227040ed800b00120dcc2d6851a80b3076c0048023003a53a48958372809b02fc7a9804d2546275c4e0404d817e19ec0258f530072185c026800b0a3e1454624833d1e82216485f858104b2116c0478352809b02fc0268f530046511c06a805b00b202fc06a80392a22002433d87c31a1a236c0e14059801212a461e80bf018644bc0698e7f01ce02fc02695110cd6002423e947d013e01042c88072809b002494840458ce2079a01ec47d03a602ac0348a20805b0c7c7bf4009801600240ee84a70046409c1d9899080130024016871d03ba177400584a7004626441d99421264d00b60048023033d00262538023232a02f401680090c064ee44c8402d807a077433d8c49005a53d2004c023007a387c05e8023007a511c02681410c6a018400480a5044601643e4806f0f2a1edc0224059828200f401194fb10da2f1c84b8635135201840048223014a00f48ca804d094e0e7c3e283a500c6033468980590d25018e0d9830111c5018631a81dd009a01842f6909700c649ec50a822303660c04471886c80c701842f690970c6a050406c81dd014632540d9812a80c318d40a080bd004600f4a2380d903ba0134a7d87c900c2028c64a941f29e9018631a8141040e49ec50a80af0112021c4ab80459ade0e6c81a403d8046009600280ba8043121490d401f9fe20b641608e7c800f1fbc003801f2a56123405f8063003e54ac306801d1d720ca419680070e160484012803d0a3642a45a8808b010a4d3c19c8061011a024401080451d0102466f082731b4502366c882731b9101866c38df71b9e0086154907300410096030898704e6035c012403d800e007c0318e0b00a5008696a84290ced001e3e58007231201ea003c7ef0042001c07d803d017e1f6a010c7ef003e018c69a8021029e498c2598006804300848524007800e00f60b487ee800f001c00fc0050fdd001e3f7801f0bc20ca41968891000e26ac01e401f811a1fbc07e80bf0652007c92790a51a0d02367da85e1058e22644f1832d0122036a031c7ef0016178400e80628107309c851808280ff279c4f5831113d101a62c48002808b09cc6be40259b2e09cc6f340058e361864322862f0c62549c5e3802510fa02d405f8d21008a01a492489630486001470a9201015a01fa002c0250e36186432295270c6634840348b590a6a001437a81ab220e0cc2034c0e301ca023475c801d12c6409403440e58952038e38d8bc7004a21f430c86450c5e348402287c51c2a12b42ec40258e3618640128644816b1c6c30c86450022348202bc05721ce08ca02cc64d042a01643838de281634b04533409f80f634ec73f4095813a299a047c69f236e0e5203fc25d0f5d01e61b6872f155501ae501806b1339013e250809f1f11009e2628026806b008c1fa8eb9006a18bc9b2808f261e008c47b909301623d5c34884ad009d00d69b2808f261e008c849938f006a038c72f4035816a4d940478e5f11ee49240118079044a424c1e49365261e242c12f8feb006a154c5e388e724aa1f243ca809500fd))) (q (q (ReplayFast.packedGroup 6 0x28ba003c6d50db600640288015000e008c1bd810f004a167c52a801d0006019452d402580460dec008800700e61b5436d8019006201442b78b4914be297400e8a1700431ef40104023802227d400889ed0daa1b6c00c805100ee00fa003c76d000d00663b687530e3200643e183c280331b743a987c307ba1bec3b680250db6017c3ca86d511ea199c32a94ed0046006438c8769002a0044013807f06fe2892013c04d102e36cc369402580220db2011c6dd026900661bc87530f861c643ca86dd00220e1403f8040802b00541fb86dd10561b7402586dd003215bc36d86d5001a00543e1877706c62a0c0188a1b0166008c533849d014d008e36d86d500a2003400a87c3003215bc3bb83630dba2a0c0298011159a018c04c845914cd006636e80530daa1b6c54180510d02006401181b71502133c0374023804e006436e80530daa1b6c0188a8314360144011802516aa07240598491005203443f887dd027a04fc4318b4516b63cfc2cf812c80531b740298023004a02540134023804e006436e86d50db600c45418a1b00a200440e591af108e20fc3f990e1005200ec2f3824b00f60184740816722e2011c09d9521004500a601380190dba1b5436d8a83235e211c028809500ea432a013c0190dba014c36a86db15060144008802d157a2b3403181cf0f7e0ee404c884710ca3cfc2228a6680331b74008801913dd008688c84ba80330d8c36e80530daa1b6c0188a8314360144006801906f600945aa8491004e00845404027804a23a45338b5b001f094c0074021a23230c200cc6dd1455005636e805300221cbc3968019155a010c5878b1515061efc00a88470fe6240c1b4813d0161006600c8833107e1cbc3aa86dd00a600440398027150600848d640198e5a1cbc3aa87210dba014c008807b004e00847408a4f00320d0c15f8a3f1eca0cac381806b1b71009e03d804480430d941bd8ab6803300dc9298ace802b2ab40148b0e801f0724010400d8012005400c80150072003405f92af11c21be44c58035004e017400786b080bb02fc01c88e1002a4abc37c898b004e00d4124861700be196c37b8ccf0dfa1f246bf8607023212d402e847b00f200fe00b8000802b002401c80bf002a238403e4015a6ca03244348990801b0024040800d0c4632a400686230bfa19e2006c085001a0ad435985f7290602fc00492af26a10036034808501fa02fc0069071215200e400a8fd7225a00fa034c069017e2a7a042c009010302fc04086fd00724aba040c0bf26a203045e38635061606ac14085ff23fd006601a8018808b4d744618e80801300240224079801226c203bc009010101d60048ea280d7002403540738012033a037c009136d01b6004822080d3002475040638012069a030c0091325004e009898080bf004c4bb405b802625d202cc009292d0146009896a809b0024056404b80122672021c009136500f60048996807700244e4402d8012269a012c0091375008e00489b8803b00244cc4017801212b2009c0170013012c00481d50085002601e8023004a00f400e8337009a00240119025007a00741978839002602fc01d8051155600b2028c03d017e00243e18051026623b4329872d0aba2f12028c9750ee501360048023204a00f400e832f107248bc0098395073e1cbc3e1813300760bf4a1a80dd12d6186ca66403b809611fc01d401d803a00f2025c03d001200147df84ea807b000c01d803d0096124c54a404b8006125401d4049a69e198454b403d801225a40ee8023007a01d2022c9e301d5010e00480230076470c23f402f815a002401180e90c5200ba01fc40f105500f6025867a80770024000402f80460024a6640138046004a010c09d004100a60e583690771003e98f80bf0072003a00dc2b51bf2370200cc0bf0051004e0748009801200bc0014009803200fc00d8043009a002423e801100be1f0c469856f0076468478a8b5d11ba0354009403b86c601e4648402f8032006c026800b001200ec01e80450092004411a80590b6639340174049807a00ec01f800908fa0e9c5968a8300a20312022c045007b00ec00c803f0036010c026800b0012008c01e80610092147c28d85a3155e016c57489a30f8654ac031855310de0664a56834b0729018e021802300322ba406c80e1033212341a48b9880b700ec026800907b22a52024c009008600fc01d803d00c201340058d0310de00f4681801b0086013400583950e5e3d4401e8d0300860024a3e803b003200fc00d804d0016008c23e80bb134604cc86180970d022abca56854f1e3a07cc505403b803200fc00d804d001611f41d090b707b615bc4228779114600ec69a851f214234aa01dc03f08fa2a0c05c80c4803300fc00d8043001211f400c86dd002251f4001803b00920e841ed858b1506031455680518ce21a1477e40498076000c00d801900221b7403d803f00860134005800900b2018402d8e8100921c4c3b6839500a2174c03194ac8077000c021800900360064008947d0dba01ec01f847d00d23c5402c806100761bf4740867100a21a04a5e40698006006c00c80110dba00fc23e806906f24684414858313dd01a6001801b002200fc4f3847d06fe20a2031cf1b0e7101861bc8dcc80bf00fc00d8043001200445038f1100ce4e74030882c8033006400484a9007e) (ReplayFast.packedGroup 4 0x4c73f800f002e39a415e82cf1cfa011c7404017801a003c40f8dfb10d23a0c00a84570005003e0098e7f184e005c779801f003600340078ad08027004405f801d002a00140098207005e39a40cc803304d221fc73b87f5068e1f1c0244013817e004c797401d80220014004807a80370044187802f010637cc02390051cf900060008d2b017e356a00cca9d001719c40014001803200d4005800108a2465420a8d76802721a40094009801200443e285a9001a498c4694013802e007400981990046007a009c021003a008c779800f06c618740068e0b299a2644319802b0d6e19243038d7f002623542e58a83143620ac02587ad01da53c2009c013003619a4230863a8047187412180df0c91008600e8f2b08262cfa00ed3651d72309a00cc00d0029005e00b80351c1d005e4348c27017e005400b91951c6d005e13a8ee6802b00d46e284131f161054065400f868e024c69f8e2f03ee48fc05040078db6001c00a86dd00220f8c03d804e800f001c3a9801700b60fda003c75307ee001c3b4876d0daa1b6c36e801100a201ec740800f0b3e01541f18056801f0054008854528b5001e00386db0daa0064028800f164e00c42b7801113ce00f45198a31142201b4010400f800e1b5436d801900a200442cf89e7007a28cc5148003001e)) (q (ReplayFast.packedGroup 2 0xb4402c8d9d00cd000600780130002001476c4001801e0004009801105b63d9405f804d0fb50006007810d0022011c3b58071000209d4164804d1c490006008804d001e1db4086801300220004a6b89ec80270afc16882d51db6011c76b400f8022003c5bb807b28960024288800d0a26000e6958002801f) (q (ReplayFast.packedGroup 1 0x5400c8001801a005405b800d001e004400080091a76002c00a4001800221a440f80050eda1dac0014005801a0014000881f000e003c0088e952a7e) (ReplayFast.packedGroup 0 0x433d801524fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29315 : (runProg 6 (evenMask 217) (s29315,get4 s29315 0) p29315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h24 h36 h44 h76 h86 h88 h90 h100 h102 h108 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7734,(R u1 Z3 1)⟩,⟨Z925,(R (R Z4929 u12 12) u76 76),Z925,Z925⟩,⟨(R Z1814 u100 100),Z6015,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2536 113),Z6901,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3742,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z5038 u12 12) u76 76),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2032,Z6168,Z2032,Z2032⟩,⟨Z2806,(R (R Z7084 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4078 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5505,Z1381,Z1381⟩,⟨Z2167,Z6455,Z2167,Z2167⟩,⟨(R u127 Z3057 127),Z7241,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z713,Z4656,Z713,Z713⟩,⟨(R u22 Z1515 22),(R Z5801 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2358,(R (R Z6734 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7801,(R u65 Z31 65)⟩,⟨Z967,(R (R Z4965 u12 12) u76 76),Z967,Z967⟩,⟨Z1896,Z6055,Z1896,Z1896⟩,⟨(R u113 Z2573 113),Z6939,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3828,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1235,(R Z5059 u90 90),Z1235,Z1235⟩,⟨(R u36 Z2048 36),Z6211,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2912,Z7112,Z2912,Z2912⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4120 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1412,(R (R Z5555 u90 90) u102 102),Z1412,Z1412⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨Z3124,Z7277,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4747 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5819,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2378,Z6762,Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1010,(R (R Z4985 u12 12) u76 76),Z1010,Z1010⟩,⟨Z1932,Z6096,Z1932,Z1932⟩,⟨(R u116 Z2682 116),Z6982,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3868,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1292,(R Z5157 u102 102),Z1292,Z1292⟩,⟨Z2113,(R (R Z6352 u24 24) u88 88),Z2113,Z2113⟩,⟨Z2978,(R (R Z7174 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z630 15),(R Z4404 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1469,Z5636,Z1469,Z1469⟩,⟨(R u44 Z2248 44),Z6575,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3195,(R (R Z7402 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z754 79),(R Z4870 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),(R Z5857 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6800 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),Z7604,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R (R Z5010 u12 12) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2004,Z6131,Z2004,Z2004⟩,⟨(R u113 Z2739 113),Z7025,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z394,Z4008,Z394,Z394⟩,⟨Z1308,(R Z5224 u90 90),Z1308,Z1308⟩,⟨Z2141,(R (R Z6386 u24 24) u88 88),Z2141,Z2141⟩,⟨Z3008,(R (R Z7208 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨Z691,Z4540,Z691,Z691⟩,⟨Z1499,Z5737,Z1499,Z1499⟩,⟨Z2338,Z6639,Z2338,Z2338⟩,⟨Z3216,(R (R Z7499 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4895 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1737,(R (R Z5974 u24 24) u88 88),Z1737,Z1737⟩,⟨(R Z2505 u108 108),Z6838,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3397,Z7689,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z7744,(R u65 Z19 65)⟩,⟨Z936,(R (R Z4933 u12 12) u76 76),Z936,Z936⟩,⟨(R u36 Z1822 36),Z6028,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2540 113),Z6906,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),(R (R Z5043 u12 12) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u36 Z2036 36),Z6184,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2846 127),(R (R Z7089 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4092 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5518 u90 90) u120 120),Z1390,Z1390⟩,⟨Z2171,Z6487,Z2171,Z2171⟩,⟨Z3068,Z7248,Z3068,Z3068⟩⟩,⟨⟨Z717,Z4672,Z717,Z717⟩,⟨Z1519,(R Z5805 u102 102),Z1519,Z1519⟩,⟨Z2362,Z6747,Z2362,Z2362⟩,⟨(R u63 Z3241 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z7819,(R u1 Z36 1)⟩,⟨Z973,(R (R (R Z4971 u12 12) u76 76) u90 90),Z973,Z973⟩,⟨Z1913,Z6067,Z1913,Z1913⟩,⟨(R u113 Z2577 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3832,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1260,(R Z5103 u90 90),Z1260,Z1260⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6228,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2940 113),Z7129,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4220 u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1427,(R (R Z5563 u90 90) u120 120),Z1427,Z1427⟩,⟨Z2230,Z6540,Z2230,Z2230⟩,⟨(R u127 Z3151 127),Z7289,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4762,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5826,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2386,(R (R Z6779 u24 24) u88 88),Z2386,Z2386⟩,⟨(R u127 Z3261 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),(R (R Z4990 u12 12) u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1936,Z6104,Z1936,Z1936⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6990,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1296,(R Z5161 u102 102),Z1296,Z1296⟩,⟨Z2125,(R (R Z6360 u24 24) u88 88),Z2125,Z2125⟩,⟨Z2984,Z7190,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4412 u90 90) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,(R Z5717 u102 102),Z1479,Z1479⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6600,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3200,(R (R Z7410 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z760 15),Z4876,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),(R Z5863 u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6807,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),Z7629,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z141,Z3699,Z141,Z141⟩,⟨(R u22 Z1083 22),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2010,Z6139,Z2010,Z2010⟩,⟨Z2750,(R (R Z7039 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z402 u88 88),Z4034,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1341,(R Z5234 u90 90),Z1341,Z1341⟩,⟨Z2145,(R (R Z6399 u24 24) u88 88),Z2145,Z2145⟩,⟨(R Z3015 u90 90),Z7215,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z695,(R Z4594 u102 102),Z695,Z695⟩,⟨Z1503,(R Z5751 u120 120),Z1503,Z1503⟩,⟨Z2344,Z6667,Z2344,Z2344⟩,⟨Z3220,(R (R Z7503 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4908 u12 12) u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1762 u100 100),Z5984,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2524 49),Z6847,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z7695,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,Z7755,(R u65 Z23 65)⟩,⟨Z949,(R (R (R Z4952 u12 12) u76 76) u90 90),Z949,Z949⟩,⟨(R u36 Z1831 36),Z6036,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2549 49),Z6910,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,(R (R Z5047 u12 12) u76 76),Z1168,Z1168⟩,⟨Z2040,Z6192,Z2040,Z2040⟩,⟨(R u127 Z2852 127),Z7095,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4100 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1395,(R Z5531 u90 90),Z1395,Z1395⟩,⟨Z2181,Z6496,Z2181,Z2181⟩,⟨(R u116 Z3099 116),Z7255,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z721,Z4732,Z721,Z721⟩,⟨Z1536,(R Z5809 u102 102),Z1536,Z1536⟩,⟨Z2366,Z6751,Z2366,Z2366⟩,⟨(R u127 Z3249 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,Z7839,(R u1 Z41 1)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R (R Z4975 u12 12) u76 76) u90 90),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R Z1922 u102 102),Z6075,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6952 u24 24) u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3849,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1282 u90 90),(R Z5114 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6287,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2952 113),Z7136,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4374 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5571 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2237 u108 108),Z6555,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4818 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1606,(R Z5835 u120 120),Z1606,Z1606⟩,⟨(R Z2395 u102 102),Z6791,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3266 63),Z7569,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1032 22),(R (R Z5001 u12 12) u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1940,(R (R Z6114 u24 24) u88 88),Z1940,Z1940⟩,⟨Z2700,Z6999,Z2700,Z2700⟩⟩,⟨⟨(R Z377 u24 24),Z3881,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1300,Z5174,Z1300,Z1300⟩,⟨Z2133,(R (R Z6367 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2990,Z7195,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z658 79),Z4486,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1483,(R (R Z5722 u102 102) u120 120),Z1483,Z1483⟩,⟨Z2300,Z6608,Z2300,Z2300⟩,⟨Z3208,Z7442,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z767 15),Z4882,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5922,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u44 Z2465 44),Z6817,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3318,Z7642,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3706,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1093 22),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2019,Z6146,Z2019,Z2019⟩,⟨(R u22 Z2769 22),Z7043,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z406,(R (R Z4056 u12 12) u76 76),Z406,Z406⟩,⟨Z1364,Z5299,Z1364,Z1364⟩,⟨(R u44 Z2149 44),Z6412,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3025 63),Z7220,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z705,(R Z4608 u102 102),Z705,Z705⟩,⟨Z1507,(R Z5792 u102 102),Z1507,Z1507⟩,⟨Z2349,Z6713,Z2349,Z2349⟩,⟨Z3224,(R (R Z7510 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z864,(R (R Z4915 u12 12) u76 76),Z864,Z864⟩,⟨(R u36 Z1772 36),Z5992,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2528 113),Z6862,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,Z7706,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z7765,(R u65 Z27 65)⟩,⟨Z960,(R (R (R Z4957 u12 12) u76 76) u102 102),Z960,Z960⟩,⟨Z1873,(R (R Z6046 u24 24) u88 88),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6934,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u22 Z259 22),Z3774,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R Z1177 u88 88),(R (R Z5053 u12 12) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2044,Z6200,Z2044,Z2044⟩,⟨(R (R Z2882 u24 24) u52 52),Z7101,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R Z485 u12 12),(R (R (R Z4110 u12 12) u76 76) u120 120),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1401,(R Z5541 u90 90),Z1401,Z1401⟩,⟨(R Z2185 u108 108),Z6507,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3110,Z7264,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4740 u12 12) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1549 u90 90),(R Z5813 u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2370,Z6755,Z2370,Z2370⟩,⟨(R u127 Z3253 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1000 116),(R (R Z4979 u12 12) u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1928,Z6086,Z1928,Z1928⟩,⟨(R u113 Z2633 113),Z6971,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3860,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,Z5137,Z1287,Z1287⟩,⟨Z2105,Z6320,Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z7159,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4392 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,(R Z5583 u90 90),Z1447,Z1447⟩,⟨(R u44 Z2243 44),Z6567,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3166 127),Z7341,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4842,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1630 u24 24),Z5841,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2399 u102 102),(R (R Z6795 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3270 63),Z7584,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1069,(R (R Z5006 u12 12) u76 76),Z1069,Z1069⟩,⟨Z1944,Z6120,Z1944,Z1944⟩,⟨(R u113 Z2731 113),Z7012,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z383,Z3885,Z383,Z383⟩,⟨Z1304,Z5183,Z1304,Z1304⟩,⟨(R u44 Z2137 44),(R (R Z6375 u24 24) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2997,(R (R Z7203 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z682,Z4526,Z682,Z682⟩,⟨Z1494,(R Z5729 u120 120),Z1494,Z1494⟩,⟨Z2327,Z6623,Z2327,Z2327⟩,⟨Z3212,Z7472,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z788 79),Z4888,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5960,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u108 108),Z6827,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3325,Z7651,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3732,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R Z5032 u12 12) u76 76),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2028,Z6155,Z2028,Z2028⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7073,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4070 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5436,Z1371,Z1371⟩,⟨Z2153,Z6442,Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z7227,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z709,Z4624,Z709,Z709⟩,⟨(R u22 Z1511 22),(R Z5796 u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2353,Z6720,Z2353,Z2353⟩,⟨Z3228,(R (R Z7515 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z4923 u12 12) u76 76) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1808,Z5999,Z1808,Z1808⟩,⟨(R u113 Z2532 113),Z6884,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,Z7717,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,Z7739,(R u1 Z5 1)⟩,⟨Z926,(R (R Z4930 u12 12) u76 76),Z926,Z926⟩,⟨(R Z1815 u100 100),Z6023,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2537 113),Z6902,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3745,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R (R (R Z5039 u12 12) u76 76) u120 120),Z1129,Z1129⟩,⟨Z2033,Z6172,Z2033,Z2033⟩,⟨(R u63 Z2814 63),(R (R Z7085 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4080 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z5510 u90 90),Z1382,Z1382⟩,⟨Z2168,Z6460,Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z7244,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z714,Z4658,Z714,Z714⟩,⟨Z1516,(R Z5802 u102 102),Z1516,Z1516⟩,⟨Z2359,Z6735,Z2359,Z2359⟩,⟨(R u63 Z3237 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7806,(R u65 Z32 65)⟩,⟨Z969,(R (R (R Z4966 u12 12) u76 76) u90 90),Z969,Z969⟩,⟨Z1897,Z6058,Z1897,Z1897⟩,⟨(R u113 Z2574 113),Z6944,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z275,Z3829,Z275,Z275⟩,⟨Z1236,Z5062,Z1236,Z1236⟩,⟨(R u36 Z2049 36),Z6212,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2920 49),Z7117,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4134 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1418 u12 12),(R (R (R Z5556 u90 90) u102 102) u120 120),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u44 Z2191 44),Z6535,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3127 63),Z7281,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4749 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5820 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2380,Z6763,Z2380,Z2380⟩,⟨(R u127 Z3258 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1011 116),(R (R Z4987 u12 12) u76 76),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1933,Z6098,Z1933,Z1933⟩,⟨(R u116 Z2688 116),Z6983,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3873,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1293,(R Z5158 u102 102),Z1293,Z1293⟩,⟨Z2115,(R (R Z6354 u24 24) u88 88),Z2115,Z2115⟩,⟨Z2980,Z7177,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z634 15),(R Z4406 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,(R Z5654 u102 102),Z1470,Z1470⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6576,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3196,(R (R Z7404 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z755 79),(R Z4871 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),(R Z5860 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6802 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),Z7616,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R (R Z5011 u12 12) u76 76),Z1075,Z1075⟩,⟨Z2006,Z6132,Z2006,Z2006⟩,⟨(R u113 Z2743 113),Z7026,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z397,Z4018,Z397,Z397⟩,⟨Z1310,(R Z5229 u90 90),Z1310,Z1310⟩,⟨Z2142,(R (R Z6388 u24 24) u88 88),Z2142,Z2142⟩,⟨Z3012,(R (R Z7211 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z692,(R Z4544 u120 120),Z692,Z692⟩,⟨Z1500,(R Z5747 u120 120),Z1500,Z1500⟩,⟨Z2339,Z6647,Z2339,Z2339⟩,⟨Z3217,(R (R Z7500 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4898 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5975 u24 24) u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2511 49),Z6839,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,Z7690,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z7746,(R u65 Z20 65)⟩,⟨Z940,(R (R (R Z4934 u12 12) u76 76) u120 120),Z940,Z940⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6030,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2546 49),Z6907,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5044 u12 12) u76 76) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2037 36),Z6186,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2847 127),(R (R Z7091 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,(R (R Z4095 u12 12) u76 76),Z455,Z455⟩,⟨Z1392,(R Z5521 u90 90),Z1392,Z1392⟩,⟨Z2172,Z6490,Z2172,Z2172⟩,⟨Z3071,Z7249,Z3071,Z3071⟩⟩,⟨⟨Z718,(R Z4710 u120 120),Z718,Z718⟩,⟨(R u22 Z1520 22),(R Z5806 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2363,Z6748,Z2363,Z2363⟩,⟨(R u63 Z3244 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3577,Z7822,(R u1 Z37 1)⟩,⟨Z978,(R (R (R Z4972 u12 12) u76 76) u90 90),Z978,Z978⟩,⟨(R Z1918 u102 102),Z6070,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2594,(R (R Z6949 u24 24) u88 88),Z2594,Z2594⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3842,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1273,(R Z5104 u90 90),Z1273,Z1273⟩,⟨(R (R Z2078 u100 100) u102 102),Z6232,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),Z7131,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,(R Z4314 u90 90),Z512,Z512⟩,⟨Z1429,(R Z5567 u90 90),Z1429,Z1429⟩,⟨Z2231,Z6543,Z2231,Z2231⟩,⟨(R u127 Z3152 127),Z7292,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4770 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5827,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2387,Z6780,Z2387,Z2387⟩,⟨(R u127 Z3263 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4991 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1937,Z6108,Z1937,Z1937⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6993,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3877,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1297,(R (R Z5162 u102 102) u120 120),Z1297,Z1297⟩,⟨Z2128,(R (R Z6362 u24 24) u88 88),Z2128,Z2128⟩,⟨Z2986,Z7191,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z648 79),(R Z4418 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,(R Z5718 u102 102),Z1480,Z1480⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6603,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3201,Z7425,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z761 15),Z4877,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1659,(R Z5869 u120 120),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6808,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),Z7633,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3701,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1084 22),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2013,Z6140,Z2013,Z2013⟩,⟨Z2753,Z7040,Z2753,Z2753⟩⟩,⟨⟨(R Z403 u88 88),(R Z4038 u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1343,Z5267,Z1343,Z1343⟩,⟨Z2146,Z6404,Z2146,Z2146⟩,⟨(R Z3016 u90 90),Z7216,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z702,(R Z4596 u102 102),Z702,Z702⟩,⟨Z1504,(R Z5789 u102 102),Z1504,Z1504⟩,⟨Z2345,Z6672,Z2345,Z2345⟩,⟨Z3221,(R (R Z7505 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4910 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),Z5988,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2525 113),Z6849,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,Z7696,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7757,(R u65 Z24 65)⟩,⟨Z950,(R (R Z4953 u12 12) u76 76),Z950,Z950⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6039,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2550 49),Z6911,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1171,(R (R Z5050 u12 12) u76 76),Z1171,Z1171⟩,⟨(R u36 Z2041 36),Z6195,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2855 u120 120),Z7096,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4104 u12 12) u76 76),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1396,(R (R Z5533 u90 90) u102 102),Z1396,Z1396⟩,⟨Z2182,Z6500,Z2182,Z2182⟩,⟨Z3101,Z7256,Z3101,Z3101⟩⟩,⟨⟨Z722,(R (R Z4733 u12 12) u76 76),Z722,Z722⟩,⟨Z1542,(R Z5810 u102 102),Z1542,Z1542⟩,⟨Z2367,Z6752,Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7842,(R u1 Z42 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R (R (R Z4976 u12 12) u76 76) u90 90) u120 120),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1925,Z6076,Z1925,Z1925⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6955 u24 24) u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),Z5127,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6292,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2953 113),Z7144,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4378 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5573 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2238 u108 108),Z6563,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7313 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4819 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1618,(R Z5836 u120 120),Z1618,Z1618⟩,⟨(R Z2396 u102 102),Z6792,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3267 63),Z7572,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,(R (R (R Z5003 u12 12) u76 76) u102 102),Z1037,Z1037⟩,⟨Z1941,(R (R Z6115 u24 24) u88 88),Z1941,Z1941⟩,⟨(R u49 Z2706 49),Z7007,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3882,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1301,(R Z5175 u120 120),Z1301,Z1301⟩,⟨Z2134,(R (R Z6370 u24 24) u88 88),Z2134,Z2134⟩,⟨Z2991,Z7196,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z660 79),(R Z4518 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,(R Z5724 u102 102),Z1490,Z1490⟩,⟨Z2317,Z6614,Z2317,Z2317⟩,⟨Z3209,Z7451,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z768 15),Z4883,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5955,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6818,Z2478,Z2478⟩,⟨Z3320,Z7643,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3726,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1094 22),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2024,Z6147,Z2024,Z2024⟩,⟨(R u22 Z2773 22),Z7044,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4064 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5311 u120 120),Z1366,Z1366⟩,⟨(R u44 Z2150 44),Z6416,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3031 63),Z7221,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z706,(R (R Z4610 u102 102) u120 120),Z706,Z706⟩,⟨(R u22 Z1508 22),(R (R Z5793 u102 102) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2350,Z6714,Z2350,Z2350⟩,⟨Z3225,(R (R Z7511 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z4917 u12 12) u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u36 Z1773 36),Z5994,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2529 113),Z6867,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7708,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,Z7768,(R u65 Z28 65)⟩,⟨Z964,(R (R Z4959 u12 12) u76 76),Z964,Z964⟩,⟨Z1892,(R (R Z6047 u24 24) u88 88),Z1892,Z1892⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6935,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u22 Z261 22),Z3823,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1179 u88 88),(R (R (R Z5054 u12 12) u76 76) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2045,Z6203,Z2045,Z2045⟩,⟨(R Z2883 u24 24),Z7106,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z492,(R (R (R Z4112 u12 12) u76 76) u120 120),Z492,Z492⟩,⟨Z1405,(R (R Z5551 u90 90) u102 102),Z1405,Z1405⟩,⟨(R Z2186 u108 108),Z6512,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u116 Z3112 116),Z7268,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1550 u86 86),(R (R Z5814 u102 102) u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2371,Z6756,Z2371,Z2371⟩,⟨(R u127 Z3254 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R (R Z4980 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1929,Z6087,Z1929,Z1929⟩,⟨(R u113 Z2634 113),Z6973,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1289,(R Z5139 u102 102),Z1289,Z1289⟩,⟨Z2107,Z6323,Z2107,Z2107⟩,⟨Z2961,Z7168,Z2961,Z2961⟩⟩,⟨⟨Z618,(R Z4394 u90 90),Z618,Z618⟩,⟨Z1452,(R Z5589 u102 102),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6568,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3175,(R (R Z7399 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z751 79),Z4852,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1631 u24 24),Z5843,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2400 u102 102),(R (R Z6796 u24 24) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3271 63),Z7587,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R (R Z5007 u12 12) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R u113 Z2732 113),Z7014,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z386,(R (R Z3974 u12 12) u76 76),Z386,Z386⟩,⟨Z1305,(R Z5187 u120 120),Z1305,Z1305⟩,⟨(R u44 Z2138 44),(R (R Z6378 u24 24) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3002,(R (R Z7204 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z688,Z4528,Z688,Z688⟩,⟨Z1495,Z5733,Z1495,Z1495⟩,⟨Z2328,Z6624,Z2328,Z2328⟩,⟨Z3213,Z7478,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z792 79),(R Z4891 u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5962,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u108 108),Z6829,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3327,Z7653,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3733,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R Z5034 u12 12) u76 76),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2029,Z6162,Z2029,Z2029⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7076,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4072 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z5447,Z1375,Z1375⟩,⟨Z2154,Z6444,Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z7231,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z710,Z4634,Z710,Z710⟩,⟨Z1512,(R Z5797 u102 102),Z1512,Z1512⟩,⟨Z2355,Z6729,Z2355,Z2355⟩,⟨Z3229,(R (R Z7516 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4924 u12 12) u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1809,Z6003,Z1809,Z1809⟩,⟨(R u113 Z2533 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,Z7728,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3510,Z7740,(R u1 Z9 1)⟩,⟨Z934,(R (R Z4931 u12 12) u76 76),Z934,Z934⟩,⟨Z1817,Z6026,Z1817,Z1817⟩,⟨(R u113 Z2538 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3746,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R (R Z5040 u12 12) u76 76),Z1141,Z1141⟩,⟨Z2034,(R (R Z6178 u24 24) u88 88),Z2034,Z2034⟩,⟨(R u63 Z2815 63),(R (R Z7087 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4086 u12 12) u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R Z5513 u90 90),Z1388,Z1388⟩,⟨Z2169,Z6463,Z2169,Z2169⟩,⟨(R u127 Z3062 127),Z7246,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z715,(R Z4664 u120 120),Z715,Z715⟩,⟨(R u22 Z1517 22),(R Z5803 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2360,Z6737,Z2360,Z2360⟩,⟨(R u63 Z3238 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z7813,(R u65 Z34 65)⟩,⟨Z970,(R (R (R Z4968 u12 12) u76 76) u90 90),Z970,Z970⟩,⟨Z1911,Z6063,Z1911,Z1911⟩,⟨(R u113 Z2575 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,⟨Z1248,Z5072,Z1248,Z1248⟩,⟨Z2050,Z6219,Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z7118,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4148,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1420 u12 12),(R (R Z5558 u90 90) u102 102),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2203,Z6536,Z2203,Z2203⟩,⟨(R u63 Z3128 63),Z7282,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4760,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5822,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2381,(R (R Z6765 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u127 Z3259 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1012 116),(R (R (R Z4988 u12 12) u76 76) u120 120),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1934,Z6100,Z1934,Z1934⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6985,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R Z5159 u102 102),Z1294,Z1294⟩,⟨Z2121,(R (R Z6356 u24 24) u88 88),Z2121,Z2121⟩,⟨Z2981,Z7186,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z645 79),(R Z4408 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,Z5656,Z1471,Z1471⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6587,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3198,(R (R Z7407 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z757 79),(R Z4872 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1655,(R Z5861 u120 120),Z1655,Z1655⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6804 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),Z7617,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1081 22),(R (R (R Z5021 u12 12) u76 76) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2007,Z6135,Z2007,Z2007⟩,⟨(R u113 Z2744 113),Z7032,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4022,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1311,(R Z5231 u90 90),Z1311,Z1311⟩,⟨Z2143,(R (R Z6394 u24 24) u88 88),Z2143,Z2143⟩,⟨(R Z3013 u90 90),(R (R Z7213 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z693,Z4548,Z693,Z693⟩,⟨Z1501,Z5748,Z1501,Z1501⟩,⟨Z2342,Z6648,Z2342,Z2342⟩,⟨Z3218,(R (R Z7501 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4906 u12 12) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5976 u24 24) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2515 49),Z6841,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,Z7691,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,Z7750,(R u65 Z21 65)⟩,⟨Z941,(R (R Z4935 u12 12) u76 76),Z941,Z941⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6031,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2547 49),Z6908,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R (R Z5045 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2038,Z6187,Z2038,Z2038⟩,⟨(R u127 Z2849 127),(R (R Z7093 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,(R (R Z4096 u12 12) u76 76),Z459,Z459⟩,⟨Z1393,(R (R Z5523 u90 90) u102 102),Z1393,Z1393⟩,⟨Z2179,Z6492,Z2179,Z2179⟩,⟨(R u44 Z3087 44),Z7250,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z719,Z4716,Z719,Z719⟩,⟨Z1529,(R Z5807 u102 102),Z1529,Z1529⟩,⟨Z2364,Z6749,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,Z7828,(R u1 Z38 1)⟩,⟨Z984,(R (R (R Z4973 u12 12) u76 76) u90 90),Z984,Z984⟩,⟨(R Z1919 u102 102),Z6071,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2610 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3847,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1274,(R Z5108 u90 90),Z1274,Z1274⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z6238 u24 24) u88 88),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2946 113),Z7133,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4334 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1438,(R Z5568 u90 90),Z1438,Z1438⟩,⟨Z2235,Z6544,Z2235,Z2235⟩,⟨(R u127 Z3153 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4813 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5829 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2390,Z6782,Z2390,Z2390⟩,⟨Z3264,(R (R Z7566 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1938,Z6110,Z1938,Z1938⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6994,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,Z5165,Z1298,Z1298⟩,⟨Z2130,(R (R Z6363 u24 24) u88 88),Z2130,Z2130⟩,⟨Z2988,Z7192,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z656 79),(R Z4420 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R Z5719 u102 102),Z1481,Z1481⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6604,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3202,Z7427,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z762 15),Z4879,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5870 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6809,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),Z7634,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z173,Z3703,Z173,Z173⟩,⟨(R u22 Z1085 22),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2015,Z6142,Z2015,Z2015⟩,⟨Z2767,Z7041,Z2767,Z2767⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4052 u12 12) u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1362,(R Z5280 u102 102),Z1362,Z1362⟩,⟨(R u44 Z2147 44),Z6408,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3017 u90 90),Z7217,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z703,(R Z4604 u102 102),Z703,Z703⟩,⟨(R u22 Z1505 22),(R Z5790 u102 102),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2347,Z6695,Z2347,Z2347⟩,⟨Z3222,(R (R Z7506 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4912 u12 12) u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u113 Z2526 113),Z6854,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,Z7697,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,Z7758,(R u65 Z25 65)⟩,⟨Z951,(R (R Z4954 u12 12) u76 76),Z951,Z951⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6042,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2551 49),Z6915,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z244,Z3771,Z244,Z244⟩,⟨Z1174,(R (R (R Z5051 u12 12) u76 76) u120 120),Z1174,Z1174⟩,⟨(R u36 Z2042 36),Z6196,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2880 u52 52),Z7097,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4106 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1398,(R Z5535 u90 90),Z1398,Z1398⟩,⟨(R Z2183 u108 108),Z6503,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u116 Z3106 116),Z7258,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z723,(R (R Z4734 u12 12) u76 76),Z723,Z723⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5811 u102 102) u120 120),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2368,Z6753,Z2368,Z2368⟩,⟨(R u127 Z3251 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,(R (R (R Z4977 u12 12) u76 76) u90 90),Z998,Z998⟩,⟨Z1926,Z6078,Z1926,Z1926⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6957 u24 24) u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),(R Z5129 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2083,(R (R Z6294 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z7148,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4380 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1445 u76 76),(R Z5577 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2240 u108 108),Z6564,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4822 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1628 u24 24),Z5839,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2397,(R (R Z6793 u24 24) u88 88),Z2397,Z2397⟩,⟨(R u63 Z3268 63),Z7577,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1049,(R (R Z5004 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1942,(R (R Z6116 u24 24) u88 88),Z1942,Z1942⟩,⟨(R u49 Z2719 49),Z7008,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3883,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1302,Z5178,Z1302,Z1302⟩,⟨Z2135,(R (R Z6371 u24 24) u88 88),Z2135,Z2135⟩,⟨Z2992,Z7200,Z2992,Z2992⟩⟩,⟨⟨Z669,(R Z4520 u102 102),Z669,Z669⟩,⟨Z1492,Z5725,Z1492,Z1492⟩,⟨Z2319,Z6615,Z2319,Z2319⟩,⟨Z3210,Z7459,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z786 79),Z4885,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5958,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2494,Z6819,Z2494,Z2494⟩,⟨Z3323,Z7645,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3729,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1095 22),(R (R Z5029 u12 12) u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2025,Z6148,Z2025,Z2025⟩,⟨(R (R Z2800 u102 102) u120 120),Z7052,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4066 u12 12) u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5418 u90 90),Z1369,Z1369⟩,⟨(R u44 Z2151 44),Z6423,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3036 63),Z7223,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z707,(R (R Z4612 u102 102) u120 120),Z707,Z707⟩,⟨(R u22 Z1509 22),(R Z5794 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2351,Z6716,Z2351,Z2351⟩,⟨Z3226,(R (R Z7512 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z888,(R (R (R Z4918 u12 12) u76 76) u120 120),Z888,Z888⟩,⟨Z1784,Z5995,Z1784,Z1784⟩,⟨(R u113 Z2530 113),Z6880,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z7710,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3560,Z7774,(R u65 Z29 65)⟩,⟨Z965,(R (R Z4962 u12 12) u76 76),Z965,Z965⟩,⟨Z1893,Z6050,Z1893,Z1893⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6936,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z262,Z3826,Z262,Z262⟩,⟨(R Z1180 u88 88),(R (R (R Z5055 u12 12) u76 76) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2046,Z6204,Z2046,Z2046⟩,⟨(R (R Z2884 u24 24) u52 52),Z7107,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z503,(R (R Z4114 u12 12) u76 76),Z503,Z503⟩,⟨Z1407,(R (R Z5552 u90 90) u102 102),Z1407,Z1407⟩,⟨Z2187,Z6519,Z2187,Z2187⟩,⟨(R u116 Z3115 116),Z7270,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4744 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5817,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2375,Z6757,Z2375,Z2375⟩,⟨(R u127 Z3255 127),(R (R Z7548 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1005 116),(R (R (R Z4982 u12 12) u76 76) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1930,Z6094,Z1930,Z1930⟩,⟨(R u113 Z2635 113),Z6975,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3862,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1290,Z5141,Z1290,Z1290⟩,⟨Z2108,Z6335,Z2108,Z2108⟩,⟨Z2965,Z7172,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z621 15),(R Z4396 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1456,Z5591,Z1456,Z1456⟩,⟨(R u44 Z2245 44),Z6571,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3177,(R (R Z7400 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z752 79),(R Z4868 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1644,(R Z5847 u120 120),Z1644,Z1644⟩,⟨Z2401,(R (R Z6797 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u63 Z3272 63),Z7588,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R (R Z5008 u12 12) u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2001,Z6124,Z2001,Z2001⟩,⟨(R u113 Z2733 113),Z7018,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z390,(R (R Z3976 u12 12) u76 76),Z390,Z390⟩,⟨Z1306,(R Z5222 u90 90),Z1306,Z1306⟩,⟨(R u44 Z2139 44),(R (R Z6379 u24 24) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3003,(R (R Z7205 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z689,Z4532,Z689,Z689⟩,⟨Z1496,Z5734,Z1496,Z1496⟩,⟨Z2329,Z6628,Z2329,Z2329⟩,⟨Z3214,(R (R Z7489 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z793 79),Z4892,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1712,Z5963,Z1712,Z1712⟩,⟨(R Z2503 u108 108),Z6830,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3392,Z7677,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z194,Z3735,Z194,Z194⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z5036 u12 12) u76 76),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2030,Z6163,Z2030,Z2030⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7082 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4074 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z5460,Z1376,Z1376⟩,⟨Z2155,Z6448,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z7236,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z711,(R Z4638 u120 120),Z711,Z711⟩,⟨Z1513,(R Z5798 u102 102),Z1513,Z1513⟩,⟨Z2356,Z6731,Z2356,Z2356⟩,⟨(R u63 Z3232 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z917,(R (R Z4926 u12 12) u76 76),Z917,Z917⟩,⟨(R Z1812 u100 100),Z6004,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2534 113),Z6892,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7729,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z7741,(R u1 Z18 1)⟩,⟨Z935,(R (R Z4932 u12 12) u76 76),Z935,Z935⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6027,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2539 113),Z6905,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3747,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1150 u24 24),(R (R Z5041 u12 12) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u36 Z2035 36),(R (R Z6180 u24 24) u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2826 63),(R (R Z7088 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4088 u12 12) u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R Z5514 u90 90),Z1389,Z1389⟩,⟨Z2170,Z6470,Z2170,Z2170⟩,⟨(R u127 Z3063 127),Z7247,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z716,Z4668,Z716,Z716⟩,⟨(R u22 Z1518 22),(R (R Z5804 u102 102) u120 120),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2361,Z6746,Z2361,Z2361⟩,⟨(R u63 Z3239 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z7817,Z35⟩,⟨Z972,(R (R (R (R Z4970 u12 12) u76 76) u90 90) u102 102),Z972,Z972⟩,⟨Z1912,Z6064,Z1912,Z1912⟩,⟨(R u113 Z2576 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3831,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1259,Z5098,Z1259,Z1259⟩,⟨Z2065,Z6227,Z2065,Z2065⟩,⟨(R u49 Z2932 49),Z7127,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4156 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1425,(R Z5562 u90 90),Z1425,Z1425⟩,⟨Z2229,Z6539,Z2229,Z2229⟩,⟨(R u63 Z3140 63),Z7288,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4761,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5825 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2384,Z6777,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1016 116),(R (R Z4989 u12 12) u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1935,Z6103,Z1935,Z1935⟩,⟨(R (R u116 Z2695 116) u120 120),Z6986,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R Z5160 u102 102),Z1295,Z1295⟩,⟨Z2122,(R (R Z6358 u24 24) u88 88),Z2122,Z2122⟩,⟨Z2983,(R (R Z7188 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4410 u90 90) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,Z5662,Z1478,Z1478⟩,⟨(R u44 Z2254 44),Z6595,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3199,(R (R Z7409 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z758,(R (R Z4873 u102 102) u120 120),Z758,Z758⟩,⟨(R Z1656 u88 88),Z5862,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6805 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),Z7622,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z139,Z3697,Z139,Z139⟩,⟨(R u22 Z1082 22),(R (R (R Z5022 u12 12) u76 76) u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2009,Z6136,Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z401,Z4024,Z401,Z401⟩,⟨Z1314,(R (R Z5232 u90 90) u120 120),Z1314,Z1314⟩,⟨Z2144,(R (R Z6398 u24 24) u88 88),Z2144,Z2144⟩,⟨(R Z3014 u90 90),(R (R Z7214 u24 24) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z694,Z4552,Z694,Z694⟩,⟨(R u22 Z1502 22),Z5749,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2343,Z6659,Z2343,Z2343⟩,⟨Z3219,(R (R Z7502 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4907 u12 12) u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5982,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2518 49),Z6846,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,Z7693,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z7752,(R u65 Z22 65)⟩,⟨Z948,(R (R Z4936 u12 12) u76 76),Z948,Z948⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6035,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2548 49),Z6909,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R (R Z5046 u12 12) u76 76),Z1167,Z1167⟩,⟨Z2039,Z6188,Z2039,Z2039⟩,⟨(R u127 Z2850 127),(R (R Z7094 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z478,(R (R Z4098 u12 12) u76 76),Z478,Z478⟩,⟨Z1394,(R Z5525 u90 90),Z1394,Z1394⟩,⟨Z2180,Z6495,Z2180,Z2180⟩,⟨(R Z3093 u52 52),Z7253,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z720,(R Z4728 u120 120),Z720,Z720⟩,⟨Z1530,(R (R Z5808 u102 102) u120 120),Z1530,Z1530⟩,⟨Z2365,(R (R Z6750 u24 24) u88 88),Z2365,Z2365⟩,⟨(R u127 Z3248 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,Z7829,(R u1 Z40 1)⟩,⟨(R Z991 u24 24),(R (R (R Z4974 u12 12) u76 76) u90 90),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z1920 u102 102),Z6072,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6951 u24 24) u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3848,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1280,(R Z5111 u90 90),Z1280,Z1280⟩,⟨(R (R Z2080 u102 102) u120 120),Z6279,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2947 113),Z7135,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4358 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5569 u90 90) u120 120),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2236 u108 108),Z6547,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4817 u90 90) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5832 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2393,Z6784,Z2393,Z2393⟩,⟨(R u63 Z3265 63),Z7567,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1031 22),(R (R Z4995 u12 12) u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1939,Z6111,Z1939,Z1939⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6997,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨Z1299,Z5173,Z1299,Z1299⟩,⟨Z2131,(R (R Z6364 u24 24) u88 88),Z2131,Z2131⟩,⟨Z2989,Z7193,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z657 79),Z4472,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,(R Z5721 u102 102),Z1482,Z1482⟩,⟨Z2295,Z6607,Z2295,Z2295⟩,⟨Z3203,Z7432,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z766 15),Z4881,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5872 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2454,Z6816,Z2454,Z2454⟩,⟨Z3317,Z7641,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z179,Z3704,Z179,Z179⟩,⟨(R u22 Z1086 22),(R (R (R (R Z5026 u12 12) u76 76) u102 102) u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2016,Z6143,Z2016,Z2016⟩,⟨(R u22 Z2768 22),Z7042,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4054 u12 12) u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1363,(R (R Z5282 u102 102) u120 120),Z1363,Z1363⟩,⟨(R u44 Z2148 44),Z6410,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3018,Z7218,Z3018,Z3018⟩⟩,⟨⟨Z704,(R Z4606 u102 102),Z704,Z704⟩,⟨Z1506,(R Z5791 u102 102),Z1506,Z1506⟩,⟨Z2348,Z6712,Z2348,Z2348⟩,⟨Z3223,(R (R Z7508 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4914 u12 12) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),Z5991,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2527 113),Z6855,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z7705,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,Z7764,(R u65 Z26 65)⟩,⟨Z952,(R (R Z4955 u12 12) u76 76),Z952,Z952⟩,⟨Z1871,Z6043,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6932 u24 24) u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z247,Z3773,Z247,Z247⟩,⟨(R Z1176 u88 88),(R (R Z5052 u12 12) u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2043 36),Z6199,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z2881 u24 24) u52 52),Z7098,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z484,(R (R Z4108 u12 12) u76 76),Z484,Z484⟩,⟨Z1399,(R Z5538 u90 90),Z1399,Z1399⟩,⟨(R Z2184 u108 108),Z6504,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u116 Z3108 116),Z7263,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4737 u12 12) u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5812 u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2369,Z6754,Z2369,Z2369⟩,⟨(R u127 Z3252 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R (R (R Z4978 u12 12) u76 76) u90 90),Z999,Z999⟩,⟨Z1927,Z6079,Z1927,Z1927⟩,⟨(R u113 Z2632 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3859,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),Z5131,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2104,Z6311,Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z7150,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4388 u90 90) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5581 u90 90) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2241,Z6566,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4823 u90 90) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,(R Z5840 u120 120),Z1629,Z1629⟩,⟨(R Z2398 u102 102),(R (R Z6794 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3269 63),Z7581,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R (R Z5005 u12 12) u76 76),Z1063,Z1063⟩,⟨Z1943,Z6118,Z1943,Z1943⟩,⟨(R u113 Z2727 113),Z7009,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z380,Z3884,Z380,Z380⟩,⟨Z1303,Z5179,Z1303,Z1303⟩,⟨Z2136,(R (R Z6372 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2994,(R (R Z7202 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z671,Z4524,Z671,Z671⟩,⟨Z1493,Z5728,Z1493,Z1493⟩,⟨Z2326,Z6622,Z2326,Z2326⟩,⟨Z3211,Z7460,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z787 79),(R Z4886 u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5959,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2495,Z6820,Z2495,Z2495⟩,⟨Z3324,Z7646,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3730,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1096 22),(R (R Z5030 u12 12) u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2027,Z6154,Z2027,Z2027⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7068 u24 24) u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4068 u12 12) u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z5424 u90 90),Z1370,Z1370⟩,⟨(R u44 Z2152 44),Z6428,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3045 127),Z7226,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z708,(R Z4620 u102 102),Z708,Z708⟩,⟨Z1510,(R Z5795 u102 102),Z1510,Z1510⟩,⟨Z2352,(R (R Z6717 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3227,(R (R Z7514 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R Z4919 u12 12) u76 76),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨(R u113 Z2531 113),Z6883,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,Z7716,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3561,Z7799,(R u65 Z30 65)⟩,⟨Z966,(R (R Z4964 u12 12) u76 76),Z966,Z966⟩,⟨Z1894,Z6052,Z1894,Z1894⟩,⟨(R u113 Z2572 113),Z6937,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3827,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1181,(R (R Z5056 u12 12) u76 76),Z1181,Z1181⟩,⟨(R u36 Z2047 36),Z6207,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2885 u24 24) u52 52),Z7108,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4116 u12 12) u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1409,(R (R Z5554 u90 90) u102 102),Z1409,Z1409⟩,⟨(R Z2188 u108 108),Z6532,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3120 u108 108),Z7276,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4745 u12 12) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5818,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2377,Z6760,Z2377,Z2377⟩,⟨(R u127 Z3256 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1006 116),(R (R Z4984 u12 12) u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1931,Z6095,Z1931,Z1931⟩,⟨(R u113 Z2636 113),Z6980,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1291,Z5147,Z1291,Z1291⟩,⟨Z2110,(R (R Z6350 u24 24) u88 88),Z2110,Z2110⟩,⟨Z2977,Z7173,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z622 15),(R Z4402 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,Z5601,Z1468,Z1468⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6572,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3194,(R (R Z7401 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z753 79),(R Z4869 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1645,Z5848,Z1645,Z1645⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6799 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),Z7596,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5009 u12 12) u76 76) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2002,Z6128,Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z7020,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z392,(R Z3994 u90 90),Z392,Z392⟩,⟨Z1307,(R Z5223 u90 90),Z1307,Z1307⟩,⟨(R u44 Z2140 44),(R (R Z6380 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3005,(R (R Z7206 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z690,Z4536,Z690,Z690⟩,⟨Z1497,Z5736,Z1497,Z1497⟩,⟨Z2330,Z6631,Z2330,Z2330⟩,⟨Z3215,(R (R Z7494 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z794 79),Z4893,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1723 36),Z5964,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2504,Z6837,Z2504,Z2504⟩,⟨Z3395,Z7688,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3739,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1101 22),(R (R Z5037 u12 12) u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u36 Z2031 36),Z6166,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z7083 u24 24) u88 88),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4076 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1377,Z5499,Z1377,Z1377⟩,⟨Z2156,Z6452,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z7237,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z712,Z4654,Z712,Z712⟩,⟨(R u22 Z1514 22),(R (R Z5799 u102 102) u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2357,Z6733,Z2357,Z2357⟩,⟨(R u63 Z3234 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z922,(R (R (R Z4928 u12 12) u76 76) u102 102),Z922,Z922⟩,⟨(R Z1813 u100 100),Z6006,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2535 113),Z6895,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,Z7732,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29315 ok29315)
