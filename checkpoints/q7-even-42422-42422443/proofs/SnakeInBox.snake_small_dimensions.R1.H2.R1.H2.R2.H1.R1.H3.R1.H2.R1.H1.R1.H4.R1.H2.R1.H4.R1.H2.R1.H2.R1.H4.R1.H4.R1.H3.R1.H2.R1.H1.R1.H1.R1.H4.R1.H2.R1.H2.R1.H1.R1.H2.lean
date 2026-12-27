import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s27656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 114362497499206) (lf 57349)) (node (lf 15637749925) (lf 963856087935844368) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758518798) (lf 7822320301741961707564) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68727060930667) (lf 801717706734059532) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (node (lf 7583686673) (lf 113254932774928) (lf 7583686673) (lf 7583686673)) (node (lf 64327135158293) (lf 1080966172666970164) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 9002947938064399990804) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408773) (lf 92369915904040) (lf 14295408773) (lf 14295408773)) (node (lf 31339772813353) (lf 837755297698627612) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 9150548940839411433544) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 1098968476817227812) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 878304194132918326) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 7822257249148155150376) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1004418176631062564) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 9002839868166017318962) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 3342675) (lf 127557308317776) (lf 1335431)) (node (lf 8633913991695816810658) (lf 783720896249823248) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843434569) (lf 9298113870836938735660) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 1044912086612508684) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293049483) (lf 92369915805712) (lf 95118293049483) (lf 95118293049483)) (node (lf 1089973376418857106) (lf 1117024657037197328) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364884) (lf 963883575726948404) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513108) (lf 6789167521225479897124) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515669) (lf 1135014319756378152) (lf 1515669) (lf 1515669)) (node (lf 94902964506261946789871642) (lf 8855392004271011168284) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556749) (lf 1117012562409111628) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672121417788) (lf 846767996659007526) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1466531) (lf 1116999922454822970) (lf 1466531) (lf 1466531)) (node (lf 118211393167559) (lf 1134999473396219944) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 14966816828) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 8117459203021131530290) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 134155988795496) (lf 11074117765)) (node (lf 7315234853) (lf 900815587817930768) (lf 7315234853) (lf 7315234853)) (node (lf 131955422773448) (lf 7822239238048180518958) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129722695761) (lf 747678909252026388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892968591) (lf 113260637044752) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 6420241642551826022428) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 7379535399074901999670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 9002812838871671652388) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 1116999921515298860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 8855211866882985787432) (lf 1548349) (lf 1548349)) (node (lf 8657805401) (lf 9298276037806919712880) (lf 8657805401) (lf 8657805401)) (node (lf 1056887) (lf 990883184735125542) (lf 1056887) (lf 1056887))) (node (node (lf 30239724216359) (lf 954876383787122766) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 6862972516317008347180) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487820840) (lf 1099000918181838922) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 114361557975096) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1384581) (lf 3309933) (lf 1044956066809086040) (lf 1384581)) (node (lf 3154468903) (lf 138546787024912) (lf 3154468903) (lf 3154468903)) (node (lf 118211795902611) (lf 8855401021365870575662) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896947) (lf 101165002326036) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 9150368772665060474908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374874) (lf 963872580610654266) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775554793) (lf 114360215797796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386137229) (lf 107214597963828) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 900812289283096616) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 1004406080929234964) (lf 1990885) (lf 1990885)) (node (lf 1153058960071049438) (lf 127554758180906) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 2751782949) (lf 1080983770423492698) (lf 2751782949) (lf 2751782949)) (node (lf 59928820162635) (lf 1116987273641361452) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052579048063144) (lf 6936714439023520940044) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359031) (lf 1098979471933669432) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548869) (lf 3457353) (lf 13288439878) (lf 548869)) (node (lf 32438747504683) (lf 783718697226534928) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967751) (lf 9150485875051465343020) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 846753703007846412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583637521) (lf 136347495530512) (lf 7583637521) (lf 7583637521)) (node (lf 64327672045589) (lf 927851479636181044) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329300565) (lf 9003056024455457079316) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5838921751) (lf 837761900606865448) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289750364200) (lf 8855337961075482624028) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6241869853) (lf 9298276015816687157320) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 1044925280752042020) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826959) (lf 1080963977066709046) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 9297996775047603634216) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1099000915765919782) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 8117414167024857743410) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3424599) (lf 120960372670546) (lf 1597579)) (node (lf 1417261) (lf 900814488306286608) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 9150566939844758159404) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 6567779561946705330196) (lf 16175194319) (lf 16175194319))) (node (node (lf 94567463469188) (lf 3489947664) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638579221) (lf 6420223628153316507676) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 963886874261880884) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041812513980628) (lf 765702102512386084) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107144219) (lf 878297596391964716) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 9150666010240467468316) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 1135043453861691468) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067049149) (lf 114360350015526) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88255274414894044227608610) (lf 1080973869248479267) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466154191170060422) (lf 9150539916047970631720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 14966931530) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 9002956961756329164850) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1171591) (lf 3228003) (lf 990902974870650954) (lf 1171591)) (node (lf 59927477723173) (lf 963865983540641808) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 7822257252446690033710) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 765693307761541140) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10035389081661512728588) (lf 119859854393360) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 774704902915325980) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901719) (lf 8855337975369133785142) (lf 8120901719) (lf 8120901719)) (node (lf 9150697582724241866934) (lf 828752497295687716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85835946946058649289785356) (lf 819750800632234030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064438813) (lf 6715398561528040243240) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585317652275527712) (lf 1004396184787566604) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 974959) (lf 6789203553321033809962) (lf 974959) (lf 974959))) (node (node (lf 88859811084653856798556166) (lf 1117005970372755534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 7822203208151649861676) (lf 58829979623499) (lf 58829979623499)) (node (lf 108807751488355205353373736) (lf 122609640243282) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309867) (lf 127555697705016) (lf 3309867) (lf 3309867)))) (node (node (node (lf 109962438164612) (lf 3482023) (lf 1099005860212703320) (lf 109962438164612)) (node (lf 131403384971407) (lf 1080963973643681808) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 9298239972726016966702) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 846758099712180244) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004465171) (lf 963877533110681628) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 900805692213329948) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 8855392020763685584954) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 11006738468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 846763051944411276) (lf 116553870237748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100905906333) (lf 981877083783725096) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990887) (lf 1004418175557320724) (lf 1990887) (lf 1990887)) (node (lf 1056893) (lf 936842188229836842) (lf 1056893) (lf 1056893))) (node (node (lf 7046766631) (lf 1117024659922944112) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710733) (lf 819749695282135084) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052578913616040) (lf 8560027917512914272268) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522871) (lf 127555966140476) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 13556711498) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 900812289282998288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 981879282807177260) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630956) (lf 115458116829196) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 1117005965339246608) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206611) (lf 1117002666804314164) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434528969722038816768052) (lf 6936723459416915230756) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1761431) (lf 954870334661230632) (lf 1761431) (lf 1761431)) (node (lf 12416639145) (lf 954848888547278876) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605901) (lf 1117005965339246668) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072701) (lf 97867675353126) (lf 2072701) (lf 2072701))) (node (node (lf 270353) (lf 1135014320695902262) (lf 270353) (lf 270353)) (node (lf 47833655336967) (lf 8855337967672552390696) (lf 47833655336967) (lf 47833655336967)) (node (lf 134155989721252) (lf 14966734898) (lf 134155989721252) (lf 134155989721252)) (node (lf 3178773) (lf 111062620389426) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3359067) (lf 14764703832) (lf 1089541)) (node (lf 7315234859) (lf 963864884028997648) (lf 7315234859) (lf 7315234859)) (node (lf 5436448785) (lf 837765192095268910) (lf 5436448785) (lf 5436448785)) (node (lf 16040911055) (lf 7305649324896429572116) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 100066497314832) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 7379454319987958022172) (lf 64325524299827) (lf 64325524299827)) (node (lf 47834326425623) (lf 1080981565829988404) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 6936777502612443775012) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361547) (lf 107213927055404) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 6715389554328785485864) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510666338460) (lf 8855401042256591503444) (lf 121510666338460) (lf 121510666338460)) (node (lf 139104664395965) (lf 127554489745446) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 95119098552453) (lf 113262784528460) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874311) (lf 9298122875837170237480) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1826904) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 9003001997752602951730) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 1044949469739286608) (lf 11208351879)) (node (lf 103915460059277) (lf 102258474123280) (lf 103915460059277) (lf 103915460059277)) (node (lf 63228026200147) (lf 8855337970971087274030) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507124957392) (lf 97866467393556) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5570453523) (lf 136352529055760) (lf 5570453523) (lf 5570453523)) (node (lf 93091568025196665124454420) (lf 8855211860285916020764) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426865737) (lf 1135007169977614390) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528305946681) (lf 9002839860469435924516) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663780156267462668) (lf 963865988708352046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 7600842277067709333544) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 14966423564) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 101166478721066) (lf 2105583) (lf 2105583))) (node (node (lf 127005338443943) (lf 1080980466318344227) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233316286277107722) (lf 9150368781461153497132) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 128108608430249) (lf 134155384815704) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326257) (lf 8117504242315940200504) (lf 3326257) (lf 3326257)))) (node (node (node (lf 5033517067) (lf 3277173) (lf 1099005860212736104) (lf 5033517067)) (node (lf 130853629149326) (lf 963872580610506768) (lf 130853629149326) (lf 130853629149326)) (node (lf 8929206032956583854226) (lf 100060658843700) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 114359142055956) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 1116999920441557020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 981870486713958428) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855819) (lf 1080973869248512072) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315186360) (lf 936838888352776228) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990895282651824268) (lf 117660831105076) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 516143) (lf 6863008542915004121128) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1099000914557960212) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 1044928579286925354) (lf 17249050873) (lf 17249050873))) (node (node (lf 7046897705) (lf 1135043456478969976) (lf 7046897705) (lf 7046897705)) (node (lf 59929625468941) (lf 9150404810258172526636) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255266891) (lf 91268860657676) (lf 8255266891) (lf 8255266891)) (node (lf 3440955) (lf 936852083834486844) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 134153975529546) (lf 1335429)) (node (lf 102815948431499) (lf 963862685005709328) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 8855364991469339918380) (lf 1712209) (lf 1712209)) (node (lf 7584211051) (lf 9396125708) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816619585683) (lf 1135023662652096528) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184283858) (lf 119852807847988) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104933028069) (lf 8560036937906308562980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 1080971124227833896) (lf 14429905047) (lf 14429905047)) (node (lf 2039993) (lf 1116978477548535836) (lf 2039993) (lf 2039993)) (node (lf 6241820701) (lf 1135023662652096588) (lf 6241820701) (lf 6241820701)) (node (lf 68726792364093) (lf 9002812839971183280166) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 417827) (lf 963877535123947578) (lf 417827) (lf 417827)) (node (lf 98530627489893313900199942) (lf 954855485617045544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 1004406083345154104) (lf 7449927751) (lf 7449927751)) (node (lf 3326229) (lf 120958225186866) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3408225) (lf 127558113624156) (lf 1155205)) (node (lf 59927477723179) (lf 1135001672419213328) (lf 59927477723179) (lf 59927477723179)) (node (lf 101553901283135817486237712) (lf 963865983540690990) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 9002749779680795328532) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 109962102112272) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 8043537106642709839900) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 1135026961187029044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 7748434241857140441124) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 1080958476085461027) (lf 14698111123) (lf 14698111123)) (node (lf 1126003273486450858) (lf 7600833269868454576168) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827035) (lf 9150666041026793046100) (lf 1827035) (lf 1827035)) (node (lf 1153060609606779068) (lf 936839989206581286) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8412490009117514285188) (lf 131954482479180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532535098593321030) (lf 9298239969427482083368) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642281) (lf 16376389748) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 103366441533496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 9003056057440805912656) (lf 13356032135)) (node (lf 95119165653132) (lf 116553870114832) (lf 95119165653132) (lf 95119165653132)) (node (lf 102158438002440724053245970) (lf 1135002771931103278) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 801722103438393364) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 878294296783290396) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 7379481341585722294300) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 7822320309438543102010) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950812216) (lf 846766897147379748) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572230805) (lf 1116988376039227438) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107357) (lf 9150368779262130241576) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 1099000914021089292) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 846770195682263082) (lf 2056415) (lf 2056415))) (node (node (lf 8486285992611741450374) (lf 1135023667417153620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 900814488306352172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803273) (lf 6125057699778824273932) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309875) (lf 1044936275599753272) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 3154485265) (lf 927851479636181008) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610195) (lf 900822184887795764) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 127553281785876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 774711499381112872) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685277846) (lf 7379517370382741323804) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8191345281055680184474) (lf 7896161336625625464904) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 9002947946860493013028) (lf 8389615707) (lf 8389615707))) (node (node (lf 221207) (lf 131948912074804) (lf 221207) (lf 221207)) (node (lf 17181409464) (lf 8855256902879259574312) (lf 17181409464) (lf 17181409464)) (node (lf 1597603) (lf 14966620196) (lf 1597603) (lf 1597603)) (node (lf 2105593) (lf 7305739413381651562546) (lf 2105593) (lf 2105593))) (node (node (lf 128105521160359) (lf 783712100156669968) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523139655) (lf 8855274919476792344620) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 7674611223571009454092) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 1044938474891575356) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 115462009143366) (lf 90117)) (node (lf 15637881001) (lf 1080949679992307728) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300615) (lf 7896107278036934131756) (lf 114912858300615) (lf 114912858300615)) (node (lf 68726792478797) (lf 101164465455116) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 3020234769) (lf 116553870311440) (lf 3020234769) (lf 3020234769)) (node (lf 64327672078421) (lf 1116994970222805044) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867061) (lf 8117513229723985657876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954848892909928580) (lf 92363473453096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 8855274910680699322396) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869909) (lf 9150566955237920948296) (lf 6241869909) (lf 6241869909)) (node (lf 16980599019) (lf 8560280132286187012132) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826971) (lf 107214598144054) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 7896044225443127574568) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 122606553071652) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 103366038880306) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 3391829) (lf 13959528528) (lf 1597575)) (node (lf 8633859947400709554314) (lf 94561490010128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523123217) (lf 8855401020266358947884) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449731119) (lf 1098955282677858316) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049477) (lf 107213658325008) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929061901273685835922) (lf 1135039055815114768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134155184283796) (lf 1080977167783411764) (lf 134155184283796) (lf 134155184283796)) (node (lf 1135043461982863588) (lf 6936741473815424745508) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12349259924) (lf 783720896249823267) (lf 12349259924) (lf 12349259924)) (node (lf 94905178124558541550665770) (lf 9298113862040845713436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 1135026961187029068) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 9002857875967457067046) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1351717) (lf 1135014320964337722) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093634) (lf 8855364989270316662824) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 122608163684412) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 9002902918560800620594) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 16375513196) (lf 11074183301)) (node (lf 4094009357) (lf 95662612267024) (lf 4094009357) (lf 4094009357)) (node (lf 16107839694) (lf 8855256906177794457646) (lf 16107839694) (lf 16107839694)) (node (lf 7584194665) (lf 9002758786880050085908) (lf 7584194665) (lf 7584194665))) (node (node (lf 927837190347636870) (lf 113262784528400) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325255864341) (lf 774704901304713244) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401685) (lf 837769591349788726) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 6936804524210208047140) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 1135014320024813612) (lf 1286173) (lf 1286173)) (node (lf 33539064504365) (lf 9150359772062875484200) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241853473) (lf 1826879) (lf 6241853473) (lf 6241853473)) (node (lf 1007735) (lf 1044926380263669798) (lf 1007735) (lf 1007735))) (node (node (lf 30239321546759) (lf 963883583041880142) (lf 30239321546759) (lf 30239321546759)) (node (lf 15638077641) (lf 7379481350381815316524) (lf 15638077641) (lf 15638077641)) (node (lf 108807456308923179341512744) (lf 1004418179583852624) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195179) (lf 115461069619256) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1646725) (lf 3342701) (lf 120953527566424) (lf 1646725)) (node (lf 7449468971) (lf 900819985864507408) (lf 7449468971) (lf 7449468971)) (node (lf 133605361361107) (lf 8855419035764380090414) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332435) (lf 7674674278363839266836) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 107212853313564) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 9297942725255005323292) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 981886979388571706) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905775456441) (lf 115459727441956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572181645) (lf 107214866432052) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 92364077432872) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 14966489108) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 11409391658) (lf 2105473) (lf 2105473))) (node (node (lf 31338833174565) (lf 1117012567442522202) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921869) (lf 1135001672419278892) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 90169349013516) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408183) (lf 108864268189756) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 134153707094086) (lf 90119)) (node (lf 32438613270539) (lf 92362466721808) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912858267791) (lf 9298059827641410191404) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792429645) (lf 108861046964236) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42332338626571) (lf 3506557) (lf 42332338626571) (lf 42332338626571)) (node (lf 1369155862459154472) (lf 138546787221520) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12544200349672429731860) (lf 954873077803057204) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727329169461) (lf 1098959680724369428) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237139) (lf 878304193193394216) (lf 1237139) (lf 1237139)) (node (lf 12416639145) (lf 9150485866255372320796) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294605) (lf 963883575726948428) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846250203) (lf 9003056033251550101540) (lf 16846250203) (lf 16846250203))) (node (node (lf 122056126677134) (lf 1080971125167358006) (lf 122056126677134) (lf 122056126677134)) (node (lf 1728707) (lf 900812289551695912) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1004400584847409194) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 8560136024794692288562) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3490135) (lf 127557442535506) (lf 1335443)) (node (lf 3020251173) (lf 94563100622864) (lf 3020251173) (lf 3020251173)) (node (lf 5436448841) (lf 9150666019036560490540) (lf 5436448841) (lf 5436448841)) (node (lf 16175194287) (lf 6789140490831622602772) (lf 16175194287) (lf 16175194287))) (node (node (lf 94568470126730) (lf 10939170832) (lf 94568470126730) (lf 94568470126730)) (node (lf 64325255864371) (lf 756690502795198492) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 1080980466318344244) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135043461982748884) (lf 765702103854563364) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959644179) (lf 107213926858796) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648923) (lf 9298239962830412316700) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 7896161339924160348238) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 115459861659686) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274378863047984037892) (lf 1080973869248479299) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 9298113868637915480104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 13959299135) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 1044932977064869938) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3309923) (lf 1044946171204403274) (lf 1237127)) (node (lf 59926403915789) (lf 1080959575597105168) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 8855274920576303972398) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192074449) (lf 9002776801278559600660) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 131952334995472) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 7822194192156302082076) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882121) (lf 9298059833138968330294) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 8117396144929766834212) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 837765199141748782) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 6862972514117985091624) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337443753328672) (lf 1004400582834143244) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 14093889000144529899582) (lf 97867943788586) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 88859811120682653817520134) (lf 1135020368882270286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 7895990184446622285868) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 1099000918718709842) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326251) (lf 12348915768) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138699) (lf 3178869) (lf 134148204101720) (lf 1138699)) (node (lf 131403384938639) (lf 900822184887795728) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 9298276001523035996206) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 9002857866071852417044) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 981891931620196380) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 85767007666204) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 9150566947541339553850) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284712) (lf 134151425392676) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990878240020267148) (lf 116561319460916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1135011022429847708) (lf 1080956277062271016) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892547) (lf 122605479329812) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 9002947950159027896362) (lf 8658034801) (lf 8658034801))) (node (node (lf 3825541157) (lf 1117024662070427760) (lf 3825541157) (lf 3825541157)) (node (lf 59929625501773) (lf 7600878308063751618604) (lf 59929625501773) (lf 59929625501773)) (node (lf 8255283307) (lf 738667311950757900) (lf 8255283307) (lf 8255283307)) (node (lf 3277113) (lf 12617351228) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 120959835799626) (lf 1106053)) (node (lf 102816082665643) (lf 92364077334544) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 1080958476085723180) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016382146554406048989228) (lf 9395961868) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 63225878470707) (lf 963886874261880848) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330785941) (lf 1135017065582231604) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676543674628493180980) (lf 91270471270436) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159251) (lf 963877533915988008) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 963856087936237596) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 1135020364117164108) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 7453286337776762372134) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 303139) (lf 107214866579514) (lf 303139) (lf 303139)) (node (lf 56630687948871) (lf 9150485872852442087464) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1004418177570586674) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 114361155321906) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 15570108504) (lf 1409392645)) (node (lf 33538124898341) (lf 981879282806915088) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965257) (lf 900815587817979950) (lf 7583965257) (lf 7583965257)) (node (lf 16040911023) (lf 7674584206371291693076) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 107214597963792) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 756690504405811228) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788950) (lf 1117010363385823284) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 97867541135396) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 927848737165393964) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 6862963506918730334248) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 9150548947436481200212) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606975708) (lf 11140956198) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 125905692598437) (lf 116561319460940) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745223) (lf 8855419032465845207080) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642343) (lf 14967079004) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 1044932977333436466) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 114356457766992) (lf 13355835527)) (node (lf 103915460010125) (lf 109955995041808) (lf 103915460010125) (lf 103915460010125)) (node (lf 63228026216531) (lf 9298059828740921819182) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541456) (lf 7305712375291212873748) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10134659219) (lf 138549404860432) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 9150359765465805717532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901705) (lf 9150566945342316298294) (lf 8120901705) (lf 8120901705)) (node (lf 66527500640313) (lf 103365099356196) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663781805736230924) (lf 981880387217866798) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 7822203205952626606120) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 122604942458892) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 828755797172748330) (lf 2105567) (lf 2105567))) (node (node (lf 100617059360903) (lf 1080980466318344259) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 9297942734051098345516) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 6051198665889813790732) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162419) (lf 8560226100085774745656) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 130853629116558) (lf 1080966172666970128) (lf 130853629116558) (lf 130853629116558)) (node (lf 8929206034056095482002) (lf 963870381587218484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 115458653700116) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981059645553156114) (lf 1135014318951071772) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135801968320663) (lf 1080949679992504348) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 1135017065582264392) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968632) (lf 8117504231320823922724) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 270363) (lf 119859854393396) (lf 270363) (lf 270363)) (node (lf 17248526521) (lf 7379517376979811090472) (lf 17248526521) (lf 17248526521)) (node (lf 1925283) (lf 1004393987374891044) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 1098971775352274986) (lf 17249050865) (lf 17249050865))) (node (node (lf 101716168335525) (lf 1135043458626453624) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285802504266) (lf 9297978762848117375020) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7181262891) (lf 747674511205515276) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 9002947960054632546364) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3195219) (lf 115462680232016) (lf 1597573)) (node (lf 129205167038635) (lf 1080956277062172688) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465229) (lf 9150512896649229615148) (lf 5436465229) (lf 5436465229)) (node (lf 7584211047) (lf 134149814779916) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017453136398098442) (lf 95668450910254) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 837769598262853778) (lf 981902372551442448) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120960574963860) (lf 131948912148532) (lf 120960574963860) (lf 120960574963860)) (node (lf 139104933028053) (lf 747687705345048612) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237141) (lf 1116985077504344104) (lf 1237141) (lf 1237141)) (node (lf 16711622825) (lf 1134992876326453276) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 981902372551442508) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 101166210285606) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1351843) (lf 981891933633462330) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 981877083783921704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 14966784056) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 127555295051826) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1220741) (lf 3440993) (lf 14764834908) (lf 1220741)) (node (lf 59926403964941) (lf 95661001654288) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595529) (lf 1080959575597154350) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 6567788569145960087572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706443) (lf 109964249595920) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 8855193845887406506012) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 1117024657037197364) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 8117369123332002562084) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 1080958479508570156) (lf 12550627467) (lf 12550627467)) (node (lf 1126003273486450842) (lf 7822194198753371848744) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827031) (lf 9298239993616737894484) (lf 1827031) (lf 1827031)) (node (lf 1139548161054572732) (lf 9002947947960004640806) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1026913085091496068) (lf 136352529055820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1477237858288402505) (lf 9298275998224501112872) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 62129453998121) (lf 1099000917913403462) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260711) (lf 9002857885863061717048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384583) (lf 3178861) (lf 990907372917162066) (lf 1384583)) (node (lf 103365704237196) (lf 117653515960336) (lf 103365704237196) (lf 103365704237196)) (node (lf 102158438020455122562727954) (lf 8855392014166615818286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 8560090972305744085012) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 783712102170083356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978131) (lf 8855337977568157040698) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643491687329514818043960) (lf 9002857874867945439268) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914386186381) (lf 1116999921649516590) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091067) (lf 9297942731852075089960) (lf 16980091067) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 1004392886789505044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 111062083518506) (lf 2023663) (lf 2023663))) (node (node (lf 8486322021408760414342) (lf 981902379597906006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 94563100688428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789159081) (lf 6272631652368769122316) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375413) (lf 990893080339775544) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 7583686701) (lf 1080973869248479248) (lf 7583686701) (lf 7583686701)) (node (lf 48933972369429) (lf 102259682132020) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 9932996628) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 878296496611885096) (lf 14295408787) (lf 14295408787)) (node (lf 1107986675685179542) (lf 819740899189112860) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029675162) (lf 8855392028460266979400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 945846088949710884) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 131954482479156) (lf 221199) (lf 221199)) (node (lf 2097340) (lf 9297978760649094119464) (lf 2097340) (lf 2097340)) (node (lf 8929278100447367282850) (lf 1004411579561197604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105585) (lf 7674674294856513683506) (lf 2105585) (lf 2105585))) (node (node (lf 15637749927) (lf 85765396856848) (lf 15637749927) (lf 15637749927)) (node (lf 61028197556295) (lf 9150422824656682041388) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 765688909715030028) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 9003056046445689634876) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 13288276038) (lf 155653)) (node (lf 1044936279962468516) (lf 1116978477548142608) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131405666967755) (lf 8043681230626878980140) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 828739304498331660) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583670313) (lf 117653516156944) (lf 7583670313) (lf 7583670313)) (node (lf 51133264076821) (lf 1135009369000722484) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306044981) (lf 1098959680724205588) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1237015) (lf 107213658423336) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 9150422815860589019164) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869901) (lf 9150666034429723279432) (lf 6241869901) (lf 6241869901)) (node (lf 16980599003) (lf 990882085223497764) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237135) (lf 954870335600754742) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 8855274917277769089064) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1099000915631702052) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 7674692309255023198258) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3424597) (lf 134154378182736) (lf 1204363)) (node (lf 8633913990596238000266) (lf 819749693805658128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 9150548925446248644652) (lf 7583965263) (lf 7583965263)) (node (lf 16175194347) (lf 6125057704176870785044) (lf 16175194347) (lf 16175194347))) (node (node (lf 774704907278172292) (lf 94568939094032) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538930286643) (lf 1135043453861691408) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 1117005965339246644) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863572) (lf 93469494558756) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269787) (lf 783720904101576748) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8043744272225569259548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 1117024657037197388) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067245789) (lf 108862791794726) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29140078370853) (lf 954873085252239432) (lf 29140078370853) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 7896161319033439420456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 1099000917242314812) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 8117477217419641045042) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3162467) (lf 8117504252211544850506) (lf 1105927)) (node (lf 7315365933) (lf 927837185984806928) (lf 7315365933) (lf 7315365933)) (node (lf 131955422773448) (lf 7379535394676855488558) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584194641) (lf 6567806583544469602324) (lf 7584194641) (lf 7584194641))) (node (node (lf 1140973581) (lf 116561319460880) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 6715389547731715719196) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882133) (lf 9150422830154240180278) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 101166076067876) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 95668450787374) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 9297933724652820332584) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657772625) (lf 1004384090159480844) (lf 8657772625) (lf 8657772625)) (node (lf 1007727) (lf 9003056034351061729318) (lf 1007727) (lf 1007727))) (node (node (lf 56628540153895) (lf 1080977171206242382) (lf 56628540153895) (lf 56628540153895)) (node (lf 127557309112518) (lf 783720898263105580) (lf 127557309112518) (lf 127557309112518)) (node (lf 108807751456828358694338600) (lf 122609506025552) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244331) (lf 12348751928) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13490266245) (lf 3285391) (lf 1098999263142838360) (lf 13490266245)) (node (lf 96218744414351) (lf 100060658843664) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 9150566940944269787182) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 103364025614356) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 927848736091652124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 819740897712701468) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388194831515674) (lf 1080966172667117626) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303956283625) (lf 11006574628) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730837) (lf 13086851124) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091053) (lf 954855485616848936) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1004411578487455764) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 134151828045866) (lf 8658067577) (lf 8658067577))) (node (node (lf 57727112241189) (lf 1135026965952036954) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625469003) (lf 6863008545114027376684) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150634525732254580904) (lf 7674584201973245181964) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424567) (lf 114361826410556) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3260747) (lf 114362765934666) (lf 155655)) (node (lf 58827831877675) (lf 819747494782369808) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405532717255) (lf 927836086473424940) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792233005) (lf 111060070252556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944059559941) (lf 3539325) (lf 15944059559941) (lf 15944059559941)) (node (lf 1369155862324903952) (lf 963883575726948368) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 102762974726248130400632852) (lf 963880277192015924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389332) (lf 6567788577942053109796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237127) (lf 107213658619944) (lf 1237127) (lf 1237127)) (node (lf 1515703) (lf 9298059818845317169180) (lf 1515703) (lf 1515703)) (node (lf 68725718605909) (lf 981897974504865868) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 1098968476817391652) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 1116992774085738550) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 7822320299542938452008) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 14966669354) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 9002857882564526833714) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3539287) (lf 14093746258) (lf 1597587)) (node (lf 4094009387) (lf 927836086473162768) (lf 4094009387) (lf 4094009387)) (node (lf 44535388905489) (lf 9298239971626505338924) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 6936714443421567451156) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907278172292) (lf 4496719888) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538661834789) (lf 6715371533333206204444) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106488855) (lf 1117009263874179124) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 9002776810074652622884) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 878301994438541356) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 6420241649148895789096) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053717661) (lf 8855401038958056620110) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 11140792358) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274414891845003001860) (lf 1117002671837872200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 8855401018067335692328) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 14966980688) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 1098976173398622258) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3342691) (lf 990902975944425546) (lf 1368199)) (node (lf 103915460059301) (lf 1116988373152940048) (lf 103915460059301) (lf 103915460059301)) (node (lf 63227757764691) (lf 9150422825756193669166) (lf 63227757764691) (lf 63227757764691)) (node (lf 141303419314385) (lf 6789203541226405904404) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 131954482479120) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337380) (lf 7895981168451274506268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385289) (lf 927841584031563830) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077785) (lf 8560118002699601379364) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280084) (lf 95668450983982) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 7379481348182792060968) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585337443753263136) (lf 1004403881369075724) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 2105595) (lf 801734199408476202) (lf 2105595) (lf 2105595))) (node (node (lf 100617059377319) (lf 963886881576763476) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081278475) (lf 8043564137036567134252) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789404873) (lf 127550328864831) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211569) (lf 134152767569976) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2885787659) (lf 3195253) (lf 9003056064037875679324) (lf 2885787659)) (node (lf 96218677297294) (lf 102259682131984) (lf 96218677297294) (lf 96218677297294)) (node (lf 8043744303020015894674) (lf 837769590141796404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 108861583835156) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 1080953531236483100) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 954848888547082268) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 9150666026733141884986) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284664) (lf 891802893421166628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282651873428) (lf 117653515960355) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516155) (lf 1116985074618105896) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1004423673115541524) (lf 1892515) (lf 1892515)) (node (lf 1056889) (lf 990885382684606506) (lf 1056889) (lf 1056889))) (node (node (lf 7046766629) (lf 1135039058432458864) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140365) (lf 8043600165833586163756) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742795) (lf 9002749775282748817420) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 134153036005436) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 127556905664586) (lf 1138821)) (node (lf 96218878664843) (lf 927833887449874448) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125265038) (lf 1116987273641558060) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824868412175078228012) (lf 120955675049996) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 92487031301390908245950482) (lf 1080980466318344208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319253) (lf 116553870311476) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187076642734132) (lf 7674593222366639472676) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642899) (lf 981891932425502760) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 981870486714155036) (lf 1515689) (lf 1515689)) (node (lf 6241820749) (lf 981901273039798348) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366109) (lf 8560090982201348735014) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 319523) (lf 927848738104918074) (lf 319523) (lf 319523)) (node (lf 56630151012359) (lf 9298059825442386935848) (lf 56630151012359) (lf 56630151012359)) (node (lf 7047274567) (lf 122607492595762) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 115460666966066) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 884824) (lf 2483134469)) (node (lf 24741897609229) (lf 1080958476085461008) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416017) (lf 95662612316206) (lf 5436416017) (lf 5436416017)) (node (lf 16040714415) (lf 8560027921910960783380) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 102265520603152) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 7822176177757792567324) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104419557713690646) (lf 1135024762163740724) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147447) (lf 7305712384087305895972) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 954870334929666092) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 7379472340983537303592) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553297944732) (lf 9150566961834990714964) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975676) (lf 134151559610406) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 774711505958748292) (lf 117660831105100) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57730333810761) (lf 9298140890235679752232) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642341) (lf 15571083368) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 9003056040948131495986) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 1098992666073038928) (lf 11208417415)) (node (lf 846771849111306380) (lf 5100699664) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102158438020456222141603906) (lf 1080959575597350958) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731804368) (lf 7674647256766074994708) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10403094675) (lf 138551552344080) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9297933718055750565916) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495457864) (lf 9150666024534118629430) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643749955258445950943320) (lf 7674692301558441803812) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86322065875085) (lf 1080959579020197934) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900734477227950124) (lf 7895990182247599030312) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 942181) (lf 1004423672578670604) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 9002839863767970807850) (lf 2056439) (lf 2056439))) (node (node (lf 6715398561535624495238) (lf 1080980471888609364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416439435) (lf 819749693805723692) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388489) (lf 81373255860236) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227955) (lf 936849884811231288) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 1116994970222805008) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 1116992771199516724) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 9932832788) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981059645083369476) (lf 774711497837576227) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 828762948696850582) (lf 1116978477548339228) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003407790235) (lf 9150512912042392404040) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 8560226089090658467876) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 131948911951907) (lf 270359) (lf 270359)) (node (lf 1540280) (lf 819747496258879528) (lf 1540280) (lf 1540280)) (node (lf 1990851) (lf 1004400584444756004) (lf 1990851) (lf 1990851)) (node (lf 2105597) (lf 6936804531906789441586) (lf 2105597) (lf 2105597))) (node (node (lf 11342766245) (lf 756690501989793808) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285802504204) (lf 7379535393577343860780) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16040943819) (lf 6567806579146423091212) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 1098981670956761148) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 13959364688) (lf 1138823)) (node (lf 102816082649227) (lf 1116985074618007568) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523155985) (lf 8855392013067104190508) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211023) (lf 936825695555420172) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017453136196747268) (lf 13086851107) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1089973376620322978) (lf 1080981565829988368) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269653364884) (lf 136347495530548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205973) (lf 9002758795676143108132) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416376981) (lf 1116999921246863400) (lf 12416376981) (lf 12416376981)) (node (lf 1531963) (lf 9150512887853136592924) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 1135024762163740748) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419772) (lf 8560118003799113007142) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1368227) (lf 1080966176089964602) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1080956277062467624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1004417078461595704) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 11946262578) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1351813) (lf 3473761) (lf 134155183489116) (lf 1351813)) (node (lf 4094009381) (lf 819750793317302288) (lf 4094009381) (lf 4094009381)) (node (lf 131955422773448) (lf 1116988373152989230) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584211053) (lf 91269397528596) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745222791) (lf 10939367440) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 9150341751067296202780) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 1135039055815114804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 8560090981101837107236) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 1080958476085649452) (lf 14698111115) (lf 14698111115)) (node (lf 1126003273486385306) (lf 7895981175048344272936) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827023) (lf 9150666044325327929434) (lf 1827023) (lf 1827023)) (node (lf 1153060609204125884) (lf 1044926379995103270) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1026915284114751620) (lf 138546787221539) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 783720896652492844) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 1004417079669555274) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 108863999754296) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3244397) (lf 1044950569250914386) (lf 1646727)) (node (lf 103365704188044) (lf 131948911951888) (lf 103365704188044) (lf 103365704188044)) (node (lf 120410953392339) (lf 9150539919346505515054) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 801722104780570644) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 7822203199355556839452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978123) (lf 9150485882748046737466) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445145505848) (lf 108862657576996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230797) (lf 1135002774548742190) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399599773) (lf 819747494782468136) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892581) (lf 1004393986301149204) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 114360618450986) (lf 2023647) (lf 2023647))) (node (node (lf 8486322024707295297670) (lf 1117010368419266646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 954857684640104492) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835670185) (lf 6567779557548658819084) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391797) (lf 1044936275868319800) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 3154452497) (lf 1117002666804314128) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045651) (lf 954865381221548084) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159669) (lf 134150351650836) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10537312389) (lf 783718705078321192) (lf 10537312389) (lf 10537312389)) (node (lf 1107986125593821334) (lf 8855256896282189807644) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029609626) (lf 9150539933640156676168) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332443) (lf 1044925280483475492) (lf 8255332443) (lf 8255332443))) (node (node (lf 10551816850932691550222) (lf 136350381572148) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 2097336) (lf 7379535391378320605224) (lf 2097336) (lf 2097336)) (node (lf 1876069) (lf 1004413778584485924) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 7748461271151486107698) (lf 3162371) (lf 3162371))) (node (node (lf 12416524453) (lf 900805692213133328) (lf 12416524453) (lf 12416524453)) (node (lf 43435743043599) (lf 900814488574951468) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 97865930522636) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 1098981670956924988) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 127556637229126) (lf 286725)) (node (lf 1400875) (lf 774711497837576208) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 8855337969871575646252) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 9002839847275296391180) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 7583670289) (lf 131948912148496) (lf 7583670289) (lf 7583670289)) (node (lf 64327403610133) (lf 109956263641140) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 9003001981259928535060) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691175955) (lf 878301994170105896) (lf 3691175955) (lf 3691175955)) (node (lf 66524279119913) (lf 900805692481929244) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369947) (lf 9298239987019668127816) (lf 8389369947) (lf 8389369947)) (node (lf 16980598971) (lf 9003001990056021557284) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826967) (lf 963877534855512118) (lf 1826967) (lf 1826967)) (node (lf 1630403) (lf 9150422822457658785832) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 14966636582) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 846774592386596914) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3359063) (lf 14093582418) (lf 1335435)) (node (lf 8633913991695749628042) (lf 837764092583575568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 8855419034664868462636) (lf 5436465169) (lf 5436465169)) (node (lf 16175194343) (lf 6272631656766815633428) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771370446980) (lf 107213926793232) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339638579237) (lf 6346436651858344083484) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 1135020364117164084) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117027414004498644) (lf 7674611236765148987428) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959660571) (lf 783720897659125804) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 9298140883638609985564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766869) (lf 1135039055815114828) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245757) (lf 111061815083046) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88253503491431971867082756) (lf 963880284506996808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 8855392010868080934952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 14966898758) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 9002947954557074407474) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 936859780415881290) (lf 4765048839)) (node (lf 7315234829) (lf 954858784151683088) (lf 7315234829) (lf 7315234829)) (node (lf 16107839688) (lf 837765193303277614) (lf 16107839688) (lf 16107839688)) (node (lf 7584161873) (lf 93468420816916) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957261) (lf 117660831105040) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299813) (lf 6862963500321660567580) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401673) (lf 7822320307239519846454) (lf 5973401673) (lf 5973401673)) (node (lf 16577650871) (lf 7674674287159932289060) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 107214061076526) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 783718697629237288) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337443753328720) (lf 1004393985764278284) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 1007679) (lf 1098969576329019430) (lf 1007679) (lf 1007679))) (node (node (lf 88859811120685952419553314) (lf 1080977173353726030) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50033081294923) (lf 7600842279266732589100) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205487591464) (lf 1099000918584492112) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260715) (lf 120958627840056) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1646761) (lf 3457393) (lf 127550597431384) (lf 1646761)) (node (lf 131403384971431) (lf 954863182198259728) (lf 131403384971431) (lf 131403384971431)) (node (lf 133604958691475) (lf 9150666020136072118318) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 7674692292762348781588) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 954870333855924252) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 837755296490618908) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 1116994970222952506) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 127554355527716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719730829) (lf 113262784528436) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091037) (lf 963862685005807656) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 8560226092389193351210) (lf 8658067569) (lf 8658067569))) (node (node (lf 3825541159) (lf 1117024657037197347) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688525) (lf 7379517379178834346028) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579047833768) (lf 738667310608580620) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506487) (lf 12617187388) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 115462277578826) (lf 286739)) (node (lf 90068884478223274941366282) (lf 837761893560287248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 954857684640301100) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623630630988) (lf 114358605185036) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42332338626565) (lf 3359103) (lf 42332338626565) (lf 42332338626565)) (node (lf 1466419) (lf 1080977167783411728) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711230484) (lf 1080973869248479284) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 112434676557187077582258228) (lf 6789149506826970382372) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1499287) (lf 927848736896958504) (lf 1499287) (lf 1499287)) (node (lf 16711622839) (lf 927827290380402716) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 1080977167783411788) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298289549712696230074) (lf 93469628776486) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270365) (lf 1116999922186387510) (lf 270365) (lf 270365)) (node (lf 56630687899719) (lf 7896107275837910876200) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547813) (lf 122606955724842) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 108863597101106) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 134154512400466) (lf 7158066364012550996100)) (node (lf 3020251149) (lf 954857684640038928) (lf 3020251149) (lf 3020251149)) (node (lf 7583965261) (lf 9298276000423524368428) (lf 7583965261) (lf 7583965261)) (node (lf 16040943791) (lf 90169885884436) (lf 16040943791) (lf 16040943791))) (node (node (lf 94568470126724) (lf 13086654480) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538661834773) (lf 6862945485923151052828) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426781003847) (lf 1135023662652096564) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147507) (lf 6789203550022498926628) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361555) (lf 878304193461829676) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 774711498374479912) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297944788) (lf 9150666037728258162766) (lf 138553297944788) (lf 138553297944788)) (node (lf 141304224522429) (lf 120957419880486) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88255274414894044026257412) (lf 113260637044812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852103) (lf 9150548923247225389096) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 14966997074) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 8560280139982768406578) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3178857) (lf 9003056054142271029322) (lf 1630343)) (node (lf 95119232770189) (lf 1135002771930857488) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834460741651) (lf 9297996778346138517550) (lf 47834460741651) (lf 47834460741651)) (node (lf 140753663541480) (lf 6936777493816350752788) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570207763) (lf 136350381572112) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 8043555121041219354652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901717) (lf 1080963973643862070) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 828752498637864996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 954870335063883822) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 783718699239850024) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585337443484827680) (lf 1004406080392364044) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 2105591) (lf 9002812842170206535722) (lf 2105591) (lf 2105591))) (node (node (lf 96218610196615) (lf 981901280086278228) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291179273090748661770) (lf 8855220876281263800364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 14966161496) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244337) (lf 936849883469054008) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033271307) (lf 3228021) (lf 1098999263142969436) (lf 5033271307)) (node (lf 130853629149350) (lf 954865381221548048) (lf 130853629149350) (lf 130853629149350)) (node (lf 8929188018558074372242) (lf 900819985864507444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 111060607123476) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931262867980292) (lf 1080971123422527516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 963856087936040988) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 927851479636213832) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521933496) (lf 9002902910864219226148) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990895282651873420) (lf 117653516083252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516151) (lf 1134999473396023336) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 122605479493652) (lf 1990891) (lf 1990891)) (node (lf 1056881) (lf 1098971775352111146) (lf 1056881) (lf 1056881))) (node (node (lf 57728185999397) (lf 1135039060579942512) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162573) (lf 8855256905078282829868) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 6567788564747913576460) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 8560226102284798001212) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 13556875338) (lf 1204357)) (node (lf 129204361732267) (lf 954855485616750608) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092016033906830) (lf 1135001672419475500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 127552744914956) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031319405306755432466) (lf 1117009263874179088) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206549) (lf 117653516156980) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 747687704002871332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 1080956280485314600) (lf 12282159239) (lf 12282159239)) (node (lf 16711622825) (lf 1080949679992700956) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 1080980466318344268) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 801732000385220646) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 954870335869190202) (lf 352291) (lf 352291)) (node (lf 98531217821735768226848834) (lf 927833887450169384) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 1099000916571226162) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 11946098738) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 16375513176) (lf 2483200005)) (node (lf 59926403964965) (lf 1116987273641295888) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965201) (lf 954858784151732270) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 738671709997269012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 107214866432016) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412501) (lf 7895963154052764991516) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 1080983764853276724) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 7674647265562168016932) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 963877534184423468) (lf 12550627475) (lf 12550627475)) (node (lf 846779546229620890) (lf 774711499985092648) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 138553297895580) (lf 9298140914424935563348) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513900345000124) (lf 8560226090190170095654) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026915284316102818) (lf 119859854393420) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1477229061658452038) (lf 9150666016837537234984) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 66528037642313) (lf 1826924) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 1098976173398786098) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 1044949470007853136) (lf 13355901063)) (node (lf 103365704237220) (lf 113254932578320) (lf 103365704237220) (lf 103365704237220)) (node (lf 102157552558725185994768402) (lf 1116988373153185838) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663492304) (lf 7748434233061047418900) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12013707411) (lf 756694358065217564) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 783712100559470620) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 900822185156345914) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 8560136017098110894116) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186389) (lf 1080971124630487086) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107373) (lf 8855220874082240544808) (lf 12685107373) (lf 12685107373)) (node (lf 876647) (lf 122604942622732) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 103365502009386) (lf 2056431) (lf 2056431))) (node (node (lf 8486322024707362447522) (lf 1117009268907638868) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 837764092583641132) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835899593) (lf 666609717912698892) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277107) (lf 9002947957855609290808) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 3154485289) (lf 109956263641104) (lf 3154485289) (lf 3154485289)) (node (lf 51133264076883) (lf 1135007169977434164) (lf 51133264076883) (lf 51133264076883)) (node (lf 16309182643) (lf 120956211920916) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645553156100) (lf 774711505823563816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1107986675685277862) (lf 1134992876326256668) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675210) (lf 9298086864632337252424) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615723) (lf 936838889694953508) (lf 8389615723) (lf 8389615723))) (node (node (lf 516129) (lf 131952334995508) (lf 516129) (lf 516129)) (node (lf 17181409464) (lf 7896026211044618059816) (lf 17181409464) (lf 17181409464)) (node (lf 1990819) (lf 1004403882979688484) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 101167015591986) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416524455) (lf 774704900767711248) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 837764093791649836) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 93467883945996) (lf 16040943787) (lf 16040943787)) (node (lf 3178813) (lf 990895279363031100) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 120960238452816) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1134999473395925008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465225) (lf 9150539918246993887276) (lf 5436465225) (lf 5436465225)) (node (lf 7449927759) (lf 76973062422540) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017453136398098436) (lf 107212852920336) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1089971177395601554) (lf 1135024762163740688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134154714497172) (lf 138546787221556) (lf 134154714497172) (lf 134154714497172)) (node (lf 139104664461525) (lf 6567806592340562624548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 1134999476013858856) (lf 1515671) (lf 1515671)) (node (lf 33539064487979) (lf 8043735265026314502172) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 1080983764853276748) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 103365233573926) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1400995) (lf 1080971125435793466) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 1116985074618302504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 1099000916973879352) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 134152364916786) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 15570141288) (lf 10000375941)) (node (lf 3020201997) (lf 837765192095219728) (lf 3020201997) (lf 3020201997)) (node (lf 14027440328) (lf 1135002771930906670) (lf 14027440328) (lf 14027440328)) (node (lf 7584211049) (lf 8560036929110215540756) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892706439) (lf 13086851088) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 9297915703657241051164) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 1135043453861691444) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 801730900873592868) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 1080971124496269356) (lf 14698373275) (lf 14698373275)) (node (lf 1126002723126591642) (lf 8043555127638289121320) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241853521) (lf 9298239996915272777818) (lf 6241853521) (lf 6241853521)) (node (lf 1056891) (lf 1098969576328855590) (lf 1056891) (lf 1056891))) (node (node (lf 1368103) (lf 138551552344140) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 6715398563727063498796) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205487820872) (lf 122609103208522) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 111063023042616) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13490266247) (lf 3260781) (lf 9003056058540317540434) (lf 13490266247)) (node (lf 1433647) (lf 136347495333904) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 9298113871936450363438) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896979) (lf 9002812830075578630164) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013756563) (lf 107212853116956) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 8855220867485170778140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 9298059835337991585850) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955257345633878072) (lf 111061680865316) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730843) (lf 100060054863924) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021037) (lf 837761893560385576) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925349) (lf 1004400583371014164) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 11409227818) (lf 1958111) (lf 1958111))) (node (node (lf 1384489) (lf 1135024766928781398) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 1080958476085526572) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063176) (lf 6789140486433576091660) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424565) (lf 9003056044246666379320) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 7583686697) (lf 1135017065582231568) (lf 7583686697) (lf 7583686697)) (node (lf 51132995624981) (lf 963872580610506804) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867109) (lf 9002902902068126203924) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14295474325) (lf 92362466721827) (lf 14295474325) (lf 14295474325)) (node (lf 1515577) (lf 7379535384781250838556) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 9298113886230101524552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 90167201955876) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 138551552344116) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 837761894768394280) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 1004417077119418404) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 828760195219259442) (lf 3187075) (lf 3187075))) (node (node (lf 128105521160357) (lf 85767007469584) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322920481182758551566) (lf 7600959372857044434988) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1126030764498567338) (lf 8560090967907697573900) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211591) (lf 111063962566726) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p27656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32fc1ab836319062bd437d812706822db402e8a5f031a1f948cc827d051230f465d80c1194a109c74a83c3233d1f9663a836f12fa468c65986b902120b843f387e5108221ec3d387f102fa0c9c0588207195b07540ed85a904e102be4be80af0b1e466a057c37b197e46ac1be897d16da46b465684a30a0202bc86c824d14be09f41448c3d19760316315826e815f0c3463a836f12fa468c0578cb306c61ae40848af505c21f843f3889110821e6c3d380c4a35b46b48c58f34a35b25f41868c7506de468c65986b902120b843f087e7112221043cd87a7015e0d8c57a8523018b0c3463a836f06820d5c6418a5f024e06340a780c502f946ae090837ca3530364069913b22091e5e41a879701e9469e2c585e1234b15a435151a382221b0a415c8411055468643d87e4a13f427c14a519f8c56193a8cec13302d106ee0ea81d7002615740dd519b807a06ea8ccc28904fa32ec8598c3ca32f1d84135818aa32b01642d783aaa32702f405c802ea32315ac01181d8a31f1af48c6c10f05f143fe21790fea04f409c23c84871ce5409e81384811ce911be1c5846ea3173cb42438e3c815f066c01e915d0aba02ba8c4c1270299461e2409028a30b1db4267851922e6460e0c78843029a1e8e3fd87a2a3031c1c19c517f8b4a17928bec6270c4a15ea8bdc10f05e945e60c785190eda449c8bbc6d522eb20ec43cc87b10f145ce0c785190a9545c62d285e0a2df39f481b847b205d11be33b846ea2db0e2c24f516b826202840b451698ee61cd2361c53b211a457436184be88df038c2375167871217f42bd51658ad6008c0ed51638bde01b42ad820f109a1f2e3fc87caa2c30364238515fa2b6457602681da88d714e429d846aa2b716b42d48760852b066414a51598eea0de28abc38b08dd455608782faa2a706742d281d6a2a31c1c19e514f8bfa020c112514d8eca1a0c38f41bd8336163c0de514b8bde17cc80b514984de451e319862f0af545160cb806d0421450e70a8e1907ca38328a0c7c10f1544fe68f85071a4d44f63b3871ea277044425e513987ce40ea89bc19700e2084289ac19b04a644b2899c6a50cd6126a898c58f0d4544be02081b4a25b01040de47998ff21e62895c55f0ac21c3a846c5af211944a6076814ca24f133c2a551258eea1ce2891c36722431dd41bd511f8ede10dc2a6511d8f821eaa88dc58d1dd144663228ee0a22f197424380cd01ea0a543e98790a22b06e43b88760a2270e1c29e853b07551b8e37186e90ec14446038820e8fa721fc3e9510f8336010c0dd510da21a16242c39042a21b3ba42c28eeaa217408c2c29024a213038c23942df86de0b7a883c58d015d44161c3805301820eaa881c041015d440603c83d8a1ff10dc2128a80829715340a5870390721c06443879c83731c0c380857a815f066c0dc40ab8156005405741d9833a076287ec07907b542360ce908ca1f71de4187837ca1ef408c87b900ca1f3162c37385e0a1ef0fa470750f58e12118c27d50f3a0460fc4707483f908220fa878c3650e6943be37f812d0649437e33b80e3053d18562ad90df0c2943b62c181aca1d71674023839ca1d30f0c03450e78c56194a872c2c7049206ba379c039014d1bbe379874f0ddd438e42e87aea1c3158c2ae83bf074d437e42d887f10893b260f68ec8a1bb064c01a824b035d436e2f68612a1b300f40da50d782c2029286ac32f03152176439885ca1a7062c868c15b0149433e16387170d25433632185c2a19707b40d550c982c600fc05350c78d8e046417c50c380ea430a862c6430c25430e03990c18236062a85fc6750e1a0a8285ec589059606ba85dc6c7023212f285cc3850cb6033c22d50b78f621e5643287948f071ec43c1879501e91b9637086e50ec142d63148652a16718ac13950b18dba42be3f0889110e942b638284faa15716340db50a980ee0292853c389214d195e2d281f905d201540ed46518ca21d4432b50a78bfa020c1ed4f658aae170a06acf510d9e3d92069c0d501a6062a852c2312139427e3e9887f10d51ede84f87b6a0f718d4139473d8a7a18d420b473b8e761d3439e480b834241ea1e7c00900060f3a3dfc58d0b1e41023c4c7890f7d200e41a88028ffb21fc405477f8efe1ff2851c19b0375428600380010b2e072284fc87f109d1f0643f87c0a13b001c00185ef041d426e088818a90a317bc2f68f5a903b1e0c40e47818f0221423ebc7830fad1ffe3c087fe879f17b41e747b991021ee284cc58d207d425e3dc88810f85425643f87b68fab163480a47c58faa21cc3e25093833606f2848c5970b891e3e41e811790d21e3a089c117022600ba086c10d021600ba847c705026a13ea846c05903b5422e1ac837aa1131fb44488882a10f035c14f50858ea21aae10a82708d4b1aac2b086a49bf7090411f822b1bf5420e77f82471bcd420678682471bd941fe32386451fb941ee06b866d053d3eee7df83e91f953b0e0c0816e8357064c0d542a5854a3b0c83d8edb054e3e32152cfbb057a0a9415c8ec0a0fb1d34099833aa0f70aac1608eb09d873b0c7ddcfbb05620b1c7574fbb9da20ab47c04ec39d863dd415a8fba9ff319143238ff899e333c42178433086e29da678d07b150e10d4678507b885610c453d50798ea641de0288055031541d63a9874d027e13ea839c03f0205) (q (ReplayFast.packedGroup 6 0x153284dc2130e9a1d4419e818123850c9e37d8326994b14ec84d40af994a02ba8e6c77b0ca92026404883c997f03f407c802e815f297c0c880af06820d9c1b18359239a32fa8dcc0b102f646e28b7c45d22752f863b7916f223d1ade13682730c5e0892057c6b714be2f8465d8773015d2f868e9828717c1138e37f83c709c5474e1b286b6a3a31dec8d64c9d8e1a13fa57ac4ff09fa117429b46b795ea32fc28f8769031e0d0452f8c9d0862024c2a68839107a1c0408b814f02f60322310c6fb024e0db428f8769031e20dc41c87ed0e0221c41938325029a053c390871f217a01b42f7865d019a024c309885b0f821f4c422820f052a1adc3108848a3971adc14a51c3842609c2057c0af235b0c541be519b8f4622328afc2030ca937e61258df8815f46b40574c83844e0962057ccbf194a02bc1ac8c830df60d8c5f0834114be06448e540af997e329457a818f0ed2147c2a6915f0ef602bc0d1919b17c232743b4818f0a3e153441c880f012e470a8e7c04d03b147365f08c830df6472e64e91c98ed2146c30691c7a2de15328e2c5a503b1470e30683f4a38316bc1d451bf8df2138a8dbc18f236d46f607f816aa37704fc38684fca3730c9c1038270a2bf32ec8af8b6ca36f447c381814ea36b043c09151b3824e053a8d8c14f0e061532057c0af235b2db452f8283235946be01e9126a35b0d945f04c75809601a2057cc75015d30f6315827092fb18d413840af95ea32fc28f897d187a02ba4bec97d15e9468e027806892fb32fc0578b6d12fa063c3b4919b0a9a10ac64e519b90721c0441b87ed06820d5c64181270df60c9c0a79199840e021c12c517f84a644ba61ec3ad14be2db413e8289050630f465d8be10c560934327826f0b1a45fa8cac357054145e637c84e0a2df1c848b1c8711071457e1448a5ea2731f2c3d451278b1a428a88bc0fb024532966528a5ea223212441b404b8092012c0c547a78f0a1e9a057c0af06f943ce0be884ca1db0e8425f40af98ea02ba659c03d036931d66598b6c8fcb1da428f854a815f2db4057830d18ea070461e8af5037e32fc3f28a5e994b10c464e47e5831a0d043f2828923322f8465d80c106ae18ac6528c8304de109c09386fb040e1da428f854d064e43a63fa8842a1af038c33b82a0815f0bfc05750cf807a428a85ec71f0b0a1c82656c19722c5226601f90d6912f06746564895833a468a449c19d22bd22460cc91168297063c0a54887899e45e2361c19d0d852216813916e91031db4893487f8b12433a43dd0f3203d21ce1f4913890d317cc88848418ef6194a41ac037217920560c990ec8ff700e487441a78326069a108c1970421083e0cb820e872f0e041cb439d87020e72170c36f05c1072e0ca81ca838f06540e341c9832a072216ec36f05b90b6e1b782da86470db419141ad832606b20d4c193035106be0c981ae852f066414b4459870a11621ccc38107310e6e1c0839a873f0e041cf4455870a115222bc38508ad1e963fd87a48feb1fec3fa47e98ff61fa20bec84102f91e8642087a08ff3210440a40118ff200423e8c7f90fa11ed63fc87b48f0b20d43c24817906a205a3c6c8350f19207e41a881e90cf21a4433481390d2204a404c8691011209643d88248fbf21ec3ef482990f620a2403c87b100d21c644388849067221c4194823910e208a407c887101d1fbe44387ee8fbb221c3ee4849912221223c3c8910f0d20c64488830904f22444134811912220423f6c8910fd91f8644887e090cb2194438482f90ca20ba3f5c8650fd51f3e43987ce8f9b22043e6484590fe21123bec87f0ef9206643f88188e9722643a5488f91261d2a426c8970e95212e44a874a9093223c3a5455b9092156a423c8470ab52116422855a8f5321342ad47a79096156a0bec7a702f91e963d4817c8f0f1e940be40118f0e00423c2c78500211df63be80108f3b063c2a68839110e1e74093814d110a1bec38f883711221fb415b8324a1cb064c2c290e486430db4190432586da0c92193c36d064d0f461c183d088b70e1422d50ad8a7242b28aec19d22b944ee29d913aa2cf067c8b3516187164582896c19b225944be0cd912ea23f064488f51378be644da880c3892201442633b9108a1bb161c86e50e1809e438285fc1a1217d43be1b690eea157066c85550fd871243f2875c38121d543d629c90f4a11f14ac84741b5833606d20dbc19b036d105e29e8416843f067c10f4223833e088a110c19f044113de29c84f687bf0e241ef43d987120f621ebc38907ad421e0d09086882714f420944118a7a104220ac53d0829076e0ce81da83af06740eb41dd833a0772112c19f04490a6e0d0829a853f068414f4473871611ca236c38b08d907560ce81d487530e1c1d444c18a76130225fc53b097d12f629d84bca10b02e484242a383420a8a14ec1a105390a860d082a0844f067c11343ab870e0eaa1d3c387074d0e8e1c383a2874b0e1c1d243db87120f6a1eec38907b911c61c58470897314ec25c44bb8a7612ea27fc53909fd13ee29c84fa89f314e427c44fd8a7213f28c7c38723294596189918e88d70e2c235514f833e453a2bcc57922c9437e2c7910ea17714ec85d50d98342437a32bc19d0cad32ce1b1897c9923162c35140af86fa2db4057897d97c21f961418a5e815f0c341bd80af1922) (ReplayFast.packedGroup 6 0x80c09141c5804a02a20e1c20d041606540e181c50f4d4a9e068866508b54a9627383d8a4b742540e450e58bde184a43fc87f24b64392951c02505354a86130828aa53f1b3c348529d8ade0a7294dc017004a029a94cc24b03554a5e26c83d0a1c7438c30952958c8e170a949c5950b854a463c085c0a51f15bc351528d8cd6036424a9156a517059c12b409980da0262944c5fd0106089a943c3e10c254a162f78844a507031c543528183e6443a8ecd1d90fcd49c62c082b724e149fe40e8800a4fb160c8ee8814a4e31974938527b8b5e01640ee52798bb21baa93bc01d014d49d620190a6a4e7013c1d452718d9a121c348526f8afe4312936c66d053949ae03c80a6a4d315fc32185c8a4cf162c353507382c641ca932c6cd015d498e36880aea4c319940688458a4bf1e0c0d6525d835e1a4492dc8650f61496601e858f2145495e02681d4a4ab0db437d8848a4a7067c0ce826ea3bf19d48ef52518d6a0a4418182dc8e431bec390524f9cc63f5c1658ec68d5700bc8c986aa834f00dc0d3524d8e9e1d6c327524b8a0e1be43b4818f23860d44905521f832202d490f854ea49304fc38684faa48f1dc434d86eca41b1da49065245824e1bec192515186be4542921c7690a0e1532822c505078e106c822524186c60dea91fc75120f209ca91ec191086a153a91dc6b902120b8218bc317246148e613986b70ea2422a91bc51f029d1fbe3f7888ea46b1ed43d45233a2c61c8a918c77906f948be41d883d10f2219c36e87490c9148b63f488429bd3091c1208de89bbf091c1208dde9c0b381411f8ecea1073c2411f8e20a0e3420c7ee86d120e1420e36686d31fc120ae359922310fa20fc415854f02ea12ca70fd083048208fc70f522b86da1bec30e8848a4531824391522782321302911c6b30db148860978168a027450c439901281bb038406e818aa423146c28e8505164d48061e185e6a3ff146c28e8515164541368a1860710e64132548c43108362a428f8c133031547be099833c9a5f34bc21b84251521472631a80c1082946de08491fe94f3106c218842b14f134be692841b1a5d43d687a8aa1085e2a2287ac431086e34922f4c66d0d4d179e2f3855d0bd141d608486b902fa1f9c16f4f89817a074c1394ced81f604040174c57807202925f0c45d09792c1662b8139053514962928be11609319631a920098af4364910829c97c33e241ac837518ae181c1ac908b0ece02bc143851b223e2f8441c86f910e21c8c3458c6523d2307c6768c2898cb0a041ac907d24463174632830b0a52436483a509b8bf608927c4cf890c0e146c143909b17f61bec5f0509b86c60dd41448be10df60c545c34ff781fe05b27c4c289050e2e7c60a8d3d86c6335618a8374960b14940578d25160a0d6484583750ec606442188cd51a4a146c2a6883910e2471c39186f90d1634f469c8ced8a523fda66ac60d185647a48f84b059a4a146c67686fb1a4a02bc3b48191086215348e48837107230ac3f6887106c61c7c3458d39160a335414890ef1a7a14a487a8f88960b0d8c9124525815e426c5828a05151246dc53a85250c0e1d9c0c78cc510721c04438872323de0c5450e828504fe28dc8f48a4ca3df2a24502837506ae02ac51b809702a60b0c70251b78a4a181c3b386fb0e42222c41f8cc5831e10bc8e14b05a13602bc5829227198a484462b8607012606343b38287223e2f848db883b10721d0c0bc91a10e0221c48f781530e462fc416182b705bd489e1438ad323d20a045705225861a0dd2908d211241e47a4911c28905022d62908c30b23da0dd41ab921098af0a1c60a91e90502315a582d09b160a02ba8fcd1f902992c165828cc58a3e146c58c4b058ece064421b911f2446489441d8839198a339c58291a10e0221c4303809317c21c8c0a9814f0e860b0c15b817905bd48963b386fb0f3a471c3038b18a44710dc3b38289050248948f68b9f157a488c5c3522595c21e74626509b815e2a845948d25244633b42928093031a10c43b491c310721c044388153213602ac615860d05061c8c5db82c3062a3812911c4310ed21e72910c67509f542fe3aa90bf05f1484e28b9212a43f0ffc409c8131079487617a86c10541486e14890eea4130424904521981ae0a6a90bc119097d485628b86fb242744f48b1911ea4230a041438bd0a41f0a241438b42a41b152c905d1630e3d48261b686b905220b7c903c7e90e95471e3b491c6a40b464c139520387160e2427c5201818209ca8ffc6b905bd445e02d8061021a445c0174e878d1603b474351fd8272062a675c6fb0df233aa8f6c30b06fa1d3c3a891eca3f7466c0a751f98f421fca8fbc03f01491e7628f879ca3eb0db43f68787064a04148f9c28f05f1426e1ab8375213647c6633827d062a2eda8f7c28105120d5c1ba909b062a2d628f6c1cd04e6061417d50f5853a0a6c06f90f4a3d7117485d51e986ae426a4bec0c112f932ee01d804b005d2db68b1854a8533086414c4a5f807202a2057ca5f015e475465d837505122db284dd09b06f50a6614c802e864f049c19351e7825e04c401751e5822212fa193c34b064d478e07f8122a3c30f1c31183fea3bf19c43b04b6d862a2db28eec5c523b71e043d651d9907e153a8ebc6670d4d47563bd837aa3a706348e18621869618828e1c51f0ed2))) (q (q (ReplayFast.packedGroup 6 0x16c409086f11b361b4c0f78baf00ce34026aec66d0d4506b615f81ac9ab3163c0f990a29aaf07d40344d55819a197484f92709a9f064c41a911d10d1351e0c482cb058a0afc1598d4f1b1236946cf8d97009a07dc171c2e3255a15a46a34d4f85660afc1628d871b42366c6c881f70cda1d7c0c4804d05c6075414e832904e135366a68db9090e36c26a6cd4d08ea11ae2358dae9a9b11ec6d847b390061eca26ec53b0a7a13726a5d11d226d352606b81029a8f0a741948896874714ec29e83a29a8b00e403b80a69a7f07d492c4d35806e03d2698c1630a6134b60c380e70245340e0fb915c99eb04846b14cd3832e08b4130886898c714ec29e92d2963f125496b49e785c60a724dec58303da4a52255cd63038f071c25581630eb21d4c29c85310a6a125c39a825301551c661d98db08957001c6a843fd832e15fc94241c7800e36d43ac875303060ff425587110e661ce42c790df1a5a093489a81df045245446a48d5725fa17bc2bf86431a96184442d909503fa35340e381f51a8d071e2cb826105ae071a255c3fd000e12ac4068719137a1d4c1bd49bd8ea646b48bf47199b6a1d7c0c487530a7235546ab87150e3235646a7858f1a5a093494082711a92193c6a382610c86141c631455b853e0cfa255c3fd000e36d43af87530c9e156c4f384ab137a35524f3c7530a7234fc3218d57137b094c1bd44ab8956190c6db44ab8a7212aa2adc55b101b1d4c1be455b808607f40da44ab8a0a44fa1fec0071b6a1d643a9853b0a7214f46a283fd1ade35b42bf880d1ae21ccc38a91011ace0e0c2f683e5137a26fc69184d91ad244246af865d0ab62174255480d9ada35bc0038d451b6a1d7c3ac87530a7214f48808d6707ca4b8c12987390c9e190c89f47a3892211aa300c6010b7d11463d1874a83331a1c69d4007800e1d7c3a9864f0a7214f41ec83d7003a159c88984430ebe1d4c32783c519e236b204ec7b5001300d42c1823f2195001e0cc8d63013a36d43af87530c9e137c6db8daf0afe002400180070a7636a41e585ed07d2190c12390c510b61ff442283d10cb6114c2288db9092e34c204ec09d1b6d1a462218dbc813b358c0cc8db50d22027424b8db8813b20341f485ed00de15fc29c8247218a21843c6809c901b1d4c6e0854306f5027604e81430a611a4640682470d2120362f68da88d2336a43ae867b0ea606646b186eb0ebe193c6da84df07060fa42bf8daf079636c432d86cd218a190c42d89e71089183e2c181aa8a87059429c849725cd150616b8d8689bf124c96b44dd9ae6463c6bd44ab8c86183a1f3c7310d5106660438183101a06646b68d6702d60f9a1fec53b0a7a165c2ca8d5d231e35921f3c3e71ae236d43a9875d1ad61bac36683fd0a122c621fec5391a410f2e29d853d0b2e16541d1cd87231e369a0cccdb3101a36d43a9853b0eba14f43758da91b7236c424186cd0332361c1fe84d9079636bc1d683b3163e369c2b483a287fb361c0c3853b0eba14e469a89e3093244246c882fd0242334c16b8d9a8797165c0ca86cd0b020e0c26c8daf25ae2c7c1e586590ac2211c3c085c503be079426e41999b7236c436684830b020e0c6a1853b0a7214f48c78da70b2a0ecc1fe84ab09b236bc1c5910925ae2c7c6c883cb0cb215840cc8847108a1e0443585c50d22077c15a84dda19e35e2255c1870a761d7429c8d3513c612648848b1f0ad2048403382f922b90ff629d85390a7a33d46818d0107fa0fec2a1854109be137425684ab21e52c760908d9e879714f41e5850901fe2c7258fc53b0a724b6a406c80d163e36cc6d483e708d6021c3ac81830a7236bc26c92b90a2e14646918b1502de0da46db8c111a5a092c6bc4b1f88d6021c0c185391ada359c0b58d6909b24bfc58f84771ad54bfe6b38d6d08d635a43ac8519257120364068d62a5fb19b494bc0d70541203624a84750ea614ec3ae85391b6e36c46d78da91b66136443985ed1a364a5c264880d1a4220743788313254e202c6c852fb83fa433a97cc03d21254bde29c853d22014bd636a884b90f2212a1cdc0470b3a0e6a979d1750db94bc60fa92c4a5df094c97152ed809e444a975caeb0a123262974c5390a7a020c2fe83dea5cf1cc429952e58cda0a82971c58f22594b8629d853925a94b7629d85391a36141c68e4d2d808606f2685c53b0a7a4b74696842715392a4e2138a92951b1d7c3a9864e950b14ec29e8d0b150a106c5464d0b8a7614f421384311a151fbe37f87ef24354b7e1448287062a2cf296ec53b0a7a109421b8a8ca5b7036423952d990ca215296bc53b0a724b5a235c66b08d54b5e06c846ca5ab0e2c88452d3809e0e92968c7690e452c8e5918507163d4b3e18c837ca59b06740cd8204a38301648e052cb8a2e1a0444092c9a2ea1b62963c7770de14b1618882faa587011c0e452c18b4a4ab294bc06f07ce4a5a95fc5a3074d4af693f8454a573112428092b8a5771c1427b52b989ee13641f38d14a56f15a40ed52b58d1a181c2df52b38bfa0f72958c3ef0c82184a2acc5590c214abe09a84fea50f17b43209286a28b17bc11d9144a55b0b8c0ed50dd85c60a7a3c1c78321b94aae08884baa44f1b1c91352a9809e0eaa8b0c21902760cda3e3c037063e033410887c70f821f5c3d582970aaa06ba3d3c0250159083627391608417) (ReplayFast.packedGroup 6 0x47c0c54ddb9bb637aa9b5d303084600e4994855f21c24d8a777c2b71c4d38c67778e31056e3ad29b1d36b1dd14cf66348279154537666f38dd8a1c3427c1ac90a89d53435c17e4e9b826204ec1b54dd9a67a4384981932908461d5c3af87510eb64d4c31a844106320c3408f8063112612fc35b818b04d202e475480a91bd24d8c9b781e91d36091c6ec536f976e13245d65353a6a60a1c13d828514114cf6981842326524cf49a9936f0ebe00e49a586b7023e062c05c80a8a6e34c34774536f9dd2091c6f1536d9dee091c6f2536b84623a929b4c76d263d4d9e20d8b9ca6cb01640ec42e980aa0ba2754ceff04623aa29b1cde90c8637ae755822f1bd54d865db8b6b0d062ee2999c0b926654d7e5d382831529376e12382311bb52a3e547841b150d4d7677b82311d4d4d663419358a6b71ad43439359a592153a0ccc68303314d5e35a92428d6f060435b826ca6ab04fc09a836aa6a74d4c50d827714954d4e13c828316ad4d4652e827918754d3e19582a0a6872e441418a7aa66b0adc36c50538c86408a784c29123f93bce828864320a5108e21185ea9bcf1d448d644238ea246b42114c278eca1a0c36c44239e124cd4981875b063230ac211858b2402179c1e084cb1e023bc45ef8a35264e031c6f344cb89924d0a211cf09266a0c646158b410eae1d7c3a8875b146a09f45e7863518320c3408f88931d2e108c6038591084e133c2648c1d18462f8434f913b097e309c6168491077e141c77944238eb616f421184cb1dea308c87084be9d2f3bf40f48e96a6874d0c61151198cae062a784c75106fa4cd4784934f0786446288dc329213d446688c911aa69f3ba43218ee6a69b2cec9a2c289145d4cfe9a2827f05122882784cf09212f0c5418c85e69e130c5478441c9a12e07223dec7bd100643aa784d335267a1d6c8708f090c864cfc99d534b8eae1d7c3a8830d11254d261308caca67f369408f932f1dfa12fc26592dfa5be28c2784d33d21c23c24776933f0eae1d7c3a88b350b7207a46048e9b061e224a9a3c26116590ba617481daa68b281c1408b2ca67b4d14322933ca68b3c243238ef6a687047c25f534180ea434299fc3b31dfd4cf63218ef4a6772cd41448a28a283450404c48099012153a99cc77f07391ade197807f0d6d4cde1978224a66b1d44994837ca66701dc136533186b60a82997d20f146d4cb635a86d88dfb05e40a445eb8ea20df21ffc765185a0d9c05543d18bd602d406483ff08020fa403785950c26216c3fe88450dfa0f42993c7570ea21a0c9938c2ca0d71b3c835532b85022f42617cbbd0502288a292cc2f0a4a28da610cbdd18421a0c60f532983fa32ca993c733264b059c0555323851216e451b53218ea21d6c375531f89a64c76979854ea63707349625319880a429a5f9c28913ed027e35a86dc81371ad45f94003813e000c04d531787824c5602792bea627109c60c5311a2ea153a433cb45051228e2324c83d10ce1922987cedf07d2378a986c3ef1bc54c2e3458687185d4c2603b80a8a60f036c14f4de1809e0e9a121cde1048a090c6f54de19bc2091c76c50e188124382980c55f0aba4c02982c04303694c0e3a8837aa603099c0ec801d04454b6e13f8c06a56304bc0724783806a1e0a3e3c2af0f8d1aae92986aa905713244154cad847632b294fc581253d490e3b29242a43f15fc9585083884e487a6f4cde9210548a63b39228a46f063c91b4e878a463a1a3cec3470f39224615b8890a5334b9c96d4d898a123622943c035253106b601b81ac9aab0adc6aa523f8afe4a1a8f0c0bd247d02de05b91e089c704b427141bb833606ea965c23b25954bfe3bd837c88d711d423552c5821e4b12922c34b2489470e0c791c290d3065c4344835832620d282ec03d20b9071e07381c6a11f14e48474f679ece098479b52e784fa09e447b52db914209dc45252d78c862d02967c427172d4b2e03685ef041d4ae627383dca52b010c942c16502054a060698102a42f1b1c90b525f8b3e16843b05243899e4b2a830c52920c147f635a82dea20f01dc0398270902715344098400a0c311748d74cc58ede181c9198cc4a0bb0804883504ba096418426c905ca35f04d427d51518eb61d5c33c917ca23b15ac2b185dea213169c1d34a81885610d420f8a80a1e710d4219842b150d3ed62cb81c89d133a2415982cb1f4d3a2674082b51ca939fe74482b5056639fa744ce5305963e8a72dce891f6a0b2c72d4e89856a0acc74450ef840246ba741d15b20ee076a6b6c4c91ad9143e225850f1d050b3e14882ce8c5b18b42bd50cb816a10a430e8400a18b020427783dca13f01dc1124dc1824e0d143b6818f0a12152c41d8837107221e43f687010dbe43bc15b814c9b7b14e48fe4da58ef24b3a235c47b090e11ac6dc4d89825235ba6bac18f029935ce0c88427248535be0c7814e9adb1db49114d6b85960adc6ba4d1b8a7614e428e85091a352c9629d8539162614145924d67824220326b2c4a724c1138627087470f0d35361868122974b13245d24d478a7614e458fc66b08e50e8e1d18d870a7614e46b28daf0cd611cc58f8d3f1af12c7e0658d4d0b0600dc6a38b1e9acb0e8c6a68d871a7e35e46a38583019e00dc58fc1ed24bd0e8e6d883a30b6212ac6b18d79163e36bc25383a30e3236c43a9853b0eba)) (q (ReplayFast.packedGroup 6 0xa1c51d522d839a0812914d3131469482656882831405481e2128a2ca3ef28541438b389e174cbc14293749d7b1db45db4e5b9d12191c71ace5b1c6a3af47854e899d123be471982b71d6d46ce3818d6ea2c72edc1418aa0a2374e1437e50b1a6760a149bf4ebd856e0b2c75e509d84f60a1c526507584f60a1c51e4649886619223dec7bd0a49418626990509f77063c1a491b29f6f1acc25a4f738ede153a73fc76f0a8d38d672d8e349c6339fc71846498b6e19221ffc56507fd3c5635b818a8c93134c3244e8b8ebe1d6c17e8333031519263b786490a9d392606f818a9c7f3d9c3228f4304c23dc26f9cfbb1c05331613088689833046417d47f98f5e1f3c145478fa4b61eaa1ffcde707fd1a762f7861310b6218c3e087b5213a06aa064c78f019114962ce92c2899704cc14f833a88a342c491d41738fc20b820a9c0df269d05460a8817302a5108e01b81aa8803114491b43ff88460ffc26581e1080209046fd823f260237ca200c75106fa331451a933f0c6a306426581e103da07ac2928ad1270a1d441bd818d016a185c3ad84271b4a0c346158bef0eda0dbc35a8e43185a0d6c5fc81270522494483a87e718461fe4088869d080114960f087510c2e422c8918bf9185a4e141b686fb1b4a0c346158bef0eca1492662c4cb267e18d43a88cc506fa2fcc1428289145a07840f681eb0ac21d44724867b0b163694186932f144a38fc1bd876b0d6a0d6c36b886710fa20fc21291c29c930a2414281ed03c228b45118bf303d61d446d2830d265e28941bd86b50ed61d5c3a8818f084a390c433835b0e66289c2809251245a1532721c683238645d436b4cc589960a1414481e10ea2185c8459123144e219c1be8a230df61d9c6624e3f9446289c3ab875f0ea2289414e829111263c52662c36d1b4a0c349978a250a4b1ad4903925089974cfc3a88525168237ec26593010d6e0df4134875f1bd514962928241047e3862292ce3f0a4a1bf45f993031b4a2d0c1a08cc506b61a7c5998b3b024e03b48c24cc58cf633144334e3f8a4a4cfc2b0855f0ebe1d441bd908b06fa1bf471f8b41048237ec11f930104d2089435b802503160a8470082b3023a375a71fc75106fa0dec3af8e3f1bf64c049b74e3f8ea20df417f837b0682448c84587570c2e2ccc433836d0df61d9c6d2830d0d4a3edc5a147a18a362cda292c75106fa4c0c37e87a10a4a2d023d0c2411bf608fc3d083291c460ad470045258a4a2fcc98186fd06824cfc31a85610eae1d445039383031a0c3471f886706b61ccc599829d0a02049c721814d0e0220e488f4e4381ce110c7444e3f9b4a2d0c37e8683198b147c6628b368a4b4c0c1ac86fd0f422d0498183590dfa1e841b3834105fe158430b88671b4a0c349c385248f4315842af82411bf608fc1128e23004a0ad41508e008dfb4e045b5469d871a12fa265c23d048208fc70443ff8ea20df42118087267e0bfc98183411ee61a740f681e107fe19ec2c587a1270a06942658ad11b4a0c346158bef0d6a1bf43b686d6899715842ae835902b6132c71f82b31e2a0c3414e47a18cf607840f6834105fe021c142828914461e845f98da5061a4cbc512876b1c851e86511858b1ee6158c2af855d06ce0d640ad8167213e0c6435284cb04da38fc05e80b9056600e40178f1501c6126a265c7570ebe1d443ad82e9232d0ffe34e81e103da4c0c1a082ff010e1e849c281a509962b4418c8c2b07fe4c9c1868bef1c871ad437e86d689970d043af875b06ce056c18c8525264e00e4025934b00d23cfc7a283c109951e8634e81e103da4c0c2b082850512390c05546fd90fa21d43d087e105ba0b8415981750df9390e511933f1ee60d9c1ac886706324cbc341934b061a390c7a38f45053a0acc32292011f4d1a7699f93031ee63a2c34e8b6b168209041158e4901553d361488f4c9c9319ec1a0855f06ce0d645dc909f170a392437d831905660c8c5db87ed0eca220c38e469d9d1619ec99f93031ee6157c9c0869d048208ac14390610155422628f91c322c648a2830c34106ce0d6450f909f141e1d9c72486fb05661c7484483228d3b3a2c98180ab140e4e041a082ff0eae185c1b3835910ce2ccc3b3836d0df61a7490786a5061a3ede59886b524121d2c59e87f520c2486c59f469d8cf61a749098b3a9d174cfc9818f730abe4c845b58e8b16813dce3af816123ee047405c807503153a2e120822b1d160b2c1598f7322363eda745ce8b1c920ad484f83291cb94c8605593812606157c1ac8161213e4c84120822b1c920b2c7b95321a60605841ac836727020bfc99f86350ac2185c9c1886726424cbc18693878d061d9c599829d16621ad414892551f6e21d432186d6a6431584187829d1d1211042eb9320a70b2f7c1418a5ca707281c2148b38a7032cbc1438a0aa6ff2cd41438a1097e74dfc1428bf2a6ff27d41438aa6a67f4d4c99f8b41146a09f45e7479d8ed21e729bec49320e53a1e5b58bb915763a1c5d3537b874e02f41364ca39946109c52e4ea184623a82211c4230bd53a660f881e71d314de63f0923aa6ef319c13c8aa0a6eb28741438bb6a6e7381c1238fe0a6d70a1c1428a16a0ff109450a4fd5a0fe3f543218fd2a6cf4d9c5d14dd980aa076a211c423260637649b593290406376c980875f26a64dbe13486b71bd7) (ReplayFast.packedGroup 6 0x46842da47419d923f6236fc4d3098e30922f8c7570ebe1d4444985b39d2e07b42d945b5896646dc224828f0cf116ce0f08f3c89c702543a8837d036e0c3417f862b1b4a1f7431985e1165a18d43ad88770eda1b7c271845f0b6616d451a8bef18460644264854f1076468443c923b03d2027a2dac76d05fe0a2499192df144a13245228efd10ea07849bc45b38c6a18ac43b8b2d168247dc5038b3d099216ca22fc45f227516ce59886b506de064447c88f50c562d043b6865904be185c841854f107620dc8d088791022212404f86d9219617c42da85b30cf61ea44918789167a149491d46df8fba1db42678741146a2f7c36f8bee8e831f743a084cf0eda0a24991925b144a027c34386b510fa221c41f8bf31cfe448c28b88668e83133c3b68a070dfa2cc436fc19126b51b6e36f87410db52f0639886a492471d5c3a8875b08be248c25e8679211a061408a826d06f60ca414d4b2d8c5618bc3198095165a2d44144893b127e451a5a8c8a7114a15ea596c8f711f6451a522c289264628c435986dc9247117c25c4877a4524e0c14492068fbb4cbc61544e3a69a30721ffd39926b90f46061818a84ef1a0c3b6932684131db434385151de902de14886b5059a02dc3ed817909c502de16687db0fba1fb443b83250e7e1b5a04ac3ff0c5602dc6d291d1083e02dc1ff91d10c564e0405b80950ea20df42b0830d06f60f441ad829d07fe18ac2af822123a209dc13c8a0d141e08241488f4d0482091c74f912f1be9025605b83ff23a218ac9c080b707fe18ac31483d122460254141875106fa1584186837b07a20d6c14e83ff0c56157c1109123016e28f451f829113f2290c05580971c0102568e88b51155228243b68427012a2d3a41ec68b01da12323d0c6b5013e0a4498f887502ea138e3f091fc87a302dc6d283ff23a218ac1e8841f883e0a0c13b8a4c883f2d6413c8a1c87a30ffc05b91d10c560f449c0827705061db43a8837d061a18a43158617149e290c5228a3d0c1a4e2435a9233110627e492a908b147d0f461ff80b70ea20df418691d10c564e04315937f0eda18a43a8861707a209e45098a15141a18349c4841b0d6a220c919925513ea422c50743d18eda18a431587510c2e2d445a78b4916b6106c9c486b50c1a220c91992551552422c5a543c78d0e1a0c5d541178d0e308205bc3ff0c5615748e8875106fa0c340eb837b06820bfc6d286290ac2157c3ab8617083e045c891835b0d3e0a7439985010a4e0f5c1e880b717a22d0c0578c1517e2306c5fd8c2903820a441e38f12816f2ffc3b680b717b22cbc5ea8ac30b7a3cda05bc76d17fe1e8441e84d30a8e20ec41b8879102220c405b85bd013e2fa45f28beb09c62fb205bcb39166e02dc59f483d97ce2fd49c78c048f432cb45e18ac117822f3426985bd1b810f462ea93290b21045e1ff862907a22ffc315855d23a21d441be830d03ae0bfc6d2855f26764d2c990843f0d0620f43d08117145a422c110934f0b16194241ec76d165a2efc5e18a210d6a16f40c8931e87a31d441bd834106fa0c3417f8da507fe4744314862b0c7215f430b85d50ca2106499d934b26421db434189230f42045c516908b107a09f451283d1144d20f65988b3307a31ad437d92551106453208bc3ff0c561d441be91d12696369499d86830eda107c1bd834105fe18a431c857d0c2e1d6c8e1818f249648cc41b8839107a4e944088871022e13248a687431c860f4413e8a3322de28c21e8c8f511f22ce41e88a068f43146c3d0892784fa28aa491c76d178a248c4938bc7177e288428d836f0d6a06442a6883b106e20e441e88791022212443881170dae0f44968441f8ea20dec1a0837d061a0bfc6d283ff23a218a43158bbd083e448c1ad9184813720ec43c86870db24e9404d5327a74a151a20fd33b26964c849d1841f0eda133c34385170baa4e9432884190a8d461699d934b274628b40769185024e289c13e8b32945b4c9c553441fa6764d2c3b69321272a4e8c2678517274a22042a38191145a107c51453a5907620e443c88710db21d0c8a653a3945e09f459d5321a6422d125dec7510c2e2f245e88bbf177a133c343876d06de1ad436c887d10ea20fc42491731582422c8918bc10df62f4a8d9d1b30a914e861f88e12a73f01ec111539984824e629cec6f902521c7c8cd814ca7371a2c05753999ed208ac77b53978d061a045b252c98df60c8a606c6cf20a12ffe5ff842b18192ffe5ff841b17f93bd696485469d2b3a5477a53958d061a045ee4f37831e1ad498f4c0d883e303277acef503c23cda74ac1ed03d23a529c9d0d7093d37ee1108ddb9bf6376a9c8c52107e9291620d8a449e9b08247a6538f8d6a1fba9c6c43f0ca1380670082311be902560c880b5012a14749c5c0c90a994e263b6834f0c1a1a0c28d8722a70f1db42a75385804a007c06142fd82320bf29c0d381050609dc51d5381941609e45a3537f96b609e450f52cf88624b3a9b7c27d084e2f1a9a7cf6b04c23cea5b6cb6d25a14d2e5118b2f04fa2ef299dcb43146e09f45e8532793ee09f45605321947209f45e952338eda1a0c9195313821212ca844c34d211148ce28f91c306a248ca844c6832111496e92d86fca413482455d530197720a0c55147ef86de1fba8c1d1830a994b0e21b9206a4b70a24511523784f6)))) (q (q (ReplayFast.packedGroup 6 0x199e33486670ec1482e3b485170d161bec9058546a64333941448a6ca63b0bec8bd86c1252d172e36385caa6030c4c8aa52c78bb24b1a777c76f1ddd496e04381689ddf064421b854e9bbb374c15b8ddc9d3f3bbc74f44bf8d7612fa5c6d25b17194b9e2d58760a50f497c2ef43c7878e4a1a96fc0fd01f2464c0c58131197d4b3e2dc8e34a553494c0179193009a09ca943c0af17521a2c5dd50b78b6e2daa78ec1e103d63c7282fc19d04e9008600c802100d12c7e2518b1f0935413e827906d09b2417a077d0b701dd49f62b48052a4ef288c5ef8289165d496e5d485b7174d3aa62fc83d68ba70d9489041b98b9a17540dc45cb8232485c85d8d011d510e8e3ab874d0ca503de2e985cb037103ce1d18db4800b03dc00280f29bf3033c0668f949bcb07c40f48f1a8d7f161c943445f8d7e117a60cc6c7183134062d7936497db37946fc84c31a012e3e5f68b8e8813102488450f7a1ee0f8e1f183ef07c23832904cfcb1f820fbc7014ef78eda152a70ec3e11f7d37e62678de599fa132467c42359bca37e470e82351ded405e2fa83d687c738641f1901697172e442178b8aa27340041d990209ff701fc19980df02813c8e2d3840d1bc13a9e7fd8f2303ca3b6a5cbd367085e2e5a6fccde51ed116a62d481d68be717cc89c88688b3f167c2c685e29bcb379411b8df89bcb379411d8ea6972f10945cb52078b7a16ec69c51f98ebe03748ab51f78b06161c81f4ff183ca49f23d3c0170f4d2e3e5c984c9171d2fb62698bec9c93068472446778cee3fc28d9d36d0482387411f936c9deb063c77a51b18a123452056c019004e02b26bac1290a1235d28cdc0e3093d19e606c8678a30b470c87483269c8704e4721446388c614da8b7c76d26b1458e28d854c978f13243598bc6a28f1db426493111ad902160bf8185010a04328a1c5f5080a0f5a404c75f0bee089c404807b03151fd61b686b506060a443a587e90fea446e8fe8179064944462938732a1ab064486a50138d02133c28b920c90e7450c809887307e2405a878c8c3083622fa86ac0930a3a46c212ac19f03360952869d0d7244d434602381ca8f331e6442c4fd3858a3a027e7cfd30d9a3f5a606cfcf181a4152858c8710e353926724802ea1071db435984c926393fc60718470819303242a44a7794f22a0453b471390921c4c36a4fef8d061a1c54c4fd986ca44927b7c1910eda10d498f4f4d803600a40534f3f8eae1d448784f3d8186037279bc2611a9d3c5686b92fd09353c4e00c8027014d3c2e00992769e034a6c1504ef5824e46ca724c75f01b63922779c21901093bc69729392901301fc70043b990120ee2324c6070c913b262db8e349d473fc43218fee9c87390c27f4e978c0e471a73fce37056e3afa72ec2b51cb9390e27e84650a6d381677986470c8a419a700c5f7044d18de2ae86368f1319b43c44df5833e066c12c49ad935a134c26489a6935b277426389ac8c6f157c31b4c73a6ae2b92614c6b318e530962fa83da97ff19b48984a2d8ea228b4319837b06fa0c3408f8d03184a09b405c8a5f0ea2026c5ff837c945b379c04d875f0ea24d4c314837b06fa047c51680391852377c06190d29bbf1d7c6ebc07500e6062a614c0390ebe0074868804a945b379c04d93530c4a1d441bd837d023e28b45ffd3291bb528569678bff142930963af826704d23c5260dd0b1268528b63af8a2d273e43525ffc41b14252fee00980150185014e02983a697e70a448db4bed898e2eba5f2c5a71bc108262678208979b134c47c47898f12127a5e5c6830d022bb2289c6f90a2604a45f64bc7a222153a5dec51b0a0e32625a8d255106d28b62fb82209253090411f8dd68643063c0938f7321d20c82443c2311d451bf66ef8e048c63228c14389188be31bf4142911a8b6b2fcc90445b39e16458a271d301050a0a1c50f42e1a6d64d7a0dbd2a90789026e6d2809a822f070491d409b910e1d448d68631022e026c271875b1252132422f8bca822f138c3a891ad06fa0c343188095036e0bfc04d875b125228b43b6845f179604242da883b0c521db408b84e3145a1ad431381d70be216cc2d8809f10ea1f8417081c103c228849b78ef0822f2ce408b8a068be31064325854f0be206445034887910e30ac27191d1267528b65df8b3104fa289208bc191084e153a04dcb5109c6474499d8b51178e133c04d8b510ea20df427186252116088489186a5022e4744313830d03ae02540db8be481372d445e3875106f60d041be830d05fe47442718a2d26961db45de84cf0a3246148b9835b01352f1e27191d1178d2d4644384e30ea22f3c6158c1d099e1db41be91ad05fe0c345a08bef17be070435a86870db221f443a883f0fc245cc9288ad121162fe2493c927178924a604a86250c4e2d44271892917992f2e5188b3d04fa2f2a5f6c14d17d7466c8a64bcd8c4e1894271809516a22f348be4be59ede3c0479f81e1268d24a6494827d11f52f369738924978f4e8c5e448f98eca063c47c4b2d824e0d148944117a72a045c5f14a45833a068417b4923a2ea1b6a47cc3510a3e1a0c9d2854a91eb49141a5812723f1221e31c863189c61d448d6933e8c5b18c431648778c8640d22dac8790b6a19ec911486787160e1c25c478983420e2c33b857a89c7379c27145b58d7204243ab875b1052) (q (ReplayFast.packedGroup 6 0x3e649e282610f921f0c40187850f720e7c0658df90a4a129427381df03ce11cc2f38f770dd219ba106c66f08e504ae1f78f9300ae3e3c10683e91f22429c7a5806d0476011c1c0819501ee39440198f9b1b220fc47cc93c504c204ac3e487c30bce1e143dc8df90a4a139c0f391431d521b8c7bb420d87d23e448538f4b00da011c1c0819501ee39440198f9b07de3e4c6c883f11f32192c9e282610f921f0c3c287b91bf2149427381df03ce0f5c7548f770dc64d3a02bcf9b07de3e4c6c883f11f320fa47c88403257e007402b83d909de062a07bcf9b103603da0acc07d080e0f6207bcf1107de3e4c6c883f11f320fa47c880f709ae139c2768f95087a05643728f9f0cb63e5c23c843f07ee100c7c7859d008e129c95e839e82b30fc47cc83e91f223c4407b84e71f2a13b422a815907de3e4c6c8820d0dc20fdc201840707a60f547c7859d008e4c541cf88050f961ed439285e7250e077c2c686bf1d651c9678883f11f320fa47c890b3278a3d2c944822306760d741af85368dc30fbc21f8f92887b192c202843c841b3644326843d080e430207bc19508aa0fbc7c983f11f320fa47c892b30a5e3d2c2f780f70dc21934395843d1f3e0fdc20185851f1e167402387251f2a083439ac5690ac2177a392cf8f0702196c39a46e181ee0fa47c892b31e9617bc1f88f9908aa14c40b2852f07de3e4c8a181951b224c647ca83850dc21d843928ea91f3e0fdc20185850cb63e3c2ce80470e6b3e5c42384a70ffe0e7a370c4550eaa1cd42c591d681ef0fc47cc84550a620594297877101ee1d54370873481ef0fa47c883f11f32364422a83ef1f26450c297877107121d842fc83dd004e03dc22353198cde083240dc81b1f354c562538f9682b313bc0ac8530a56b026c98c8258903b076c8a9805104e111561f78f9307e23e641f48f9108ea125c2498f9f1f2a3e5c2c2865b0c023e3c25384551e22206e0fd804d007601a222ac59d070a0fa47c8845507ee429c9a48f4a88ab0fa47c8859d008e0e7c40288010f9620749e284551e96135c959412b80da077c0fd82011e223acc0238261006a04aa300c4032629003e253859507021b3423c865b1036003c006839d10021dfc3ff8865109e211c300868c9037196c2ca8585094e1b3422c881b10321e0443592b4813b027442c478385961e0a7c6c66b09ce11c2735c58b1f3d393e15a82c70596393a72fce5f05660b147c64e5f9cd60ab472f53018d7a4c02391c3510d061c8a9e3c1270696053a9c9c7792725434e86990c681ef1dc432580f69907005401c803d190544ce89986a28d3b08dc2c381e104c2191434e53c584c24b2a9e1c261041d0c962b485610bc90c8e1b291d485b70a4441d883723421fb4192832302f2081c16d81bf04dd4f063ce80aea77f081c19153bd89464ae424f536b80764daa3d0c4d30ede10cc3d0471b8cfe181438d4823904620e29ddc77b06ed4ee621391c2a76f1c1c89250d5886243529dac36522b14ece2ae85690d514ec611d8f54a75f0d1c0785397a72e2dba9d5d3ab1c350fb61f683eb1c310a560688294a75b160c0d453aba0860fbc812531fa07e0fbc810504f8ac615d448689bb136626e44df89b70b721a04350904ea503061409151fd83464d6488dcf9f056639f2871c5831f91417e80e83ef1c25309e2b3855f0bc12db62b585630bc11fd62b685650bc11fc62b3855f0bbd1f6e0cf905e8aa7092c2a94799a3ce05a23c9c58721c61afa3c7c5970b8518ee01d928102b243022a9d0351cf611ec816417389a61db42de83050382027c98f887502ea05ca16ecda506fa1dec2f342cf9622147c68c42cd8ed22db2095c12b0aa615440e4c1c9041d04ae0d581070f56155c3e0820e820f1e3c0d540f186060a4435a86fb0eca1a0c88d87db10ea220c16782cd184e1b5c38f871d006e12142bf81070fe249141928323025617bc11b87f50c7603c43c9885d0a36184a083c6830df61d9414883032236220c38e871f0d6a21d436b857f0fb60b3c61382cd006e468416e91fd03ca165c08387f50c761e629d4c31502451e66242851f09a603c43cc85c2a74f1dec327511b8fc21fb488d53a58a3e063c90646338c661d8209ec03b020504e609e8138a6db00e49b653a38d761de4378539b86c647529ccc13502d547ee8fd871ea72b14dc924470d827e1c3419d539386320de2876c6bb21d94e3e2b285770d4104e609c802ea713168c9395383897612e40c2875b082903de07b8760993b060427f470b827e3272384c7090e1615ea9bfc08107b91dce3b98652a6f30104851529f85864a7a9b7c16324d700e4935536d80f200ba0f7c077005d06b60f781aca6d7036401753658d7644ea14ac66505294d7e38b85850c21355e8678cef8aba473a2f9c1970be529e601e804d1aad29de53b8a79084e33ba9aec6bd0ec14ace04192b280b301649ae41c5802e071283bd07703b94d669ac82cb056a39429aec5af074d4d6e6058bd90d06302284dc33121354d6671782b71d654c9e31590b3264e09ba9a7c5670abe17929a6d1df053949762c4925ca68f4d1c4ec89f30d0e25fa9a3c67313ae1a0c4b55119a23242ca9a1c271017a076a339c681273519be339866f0ec14cee3bd919ea65f02e413847f9847e00240f687f8a64f02e4112532383fe42aa334c5a503b5) (ReplayFast.packedGroup 6 0x1b961e083bf03b2139471f86510dca019c99f46e580ce28246d290cf168e2d642c7843720b21a0c2e98b5a8cb3464c139826d042a026a0ecc387009e066c01e802f077e0f0432884e503b2019c372865917391b9603b933300f22e745ab86e11ecd0766328905700ce3d0c50d80c71c4201dc99981d91ee1196698f8e168c9b0f0477344e58782139426a463b833e020c01745f982ce42a2272c1df219e163c2af8cb3078218ec1df86510bf213940f381e91f92408481f8645024239e432680250cb23fa41648cab19364ef4370c3e12029196681f9021045245fc1268e171ec24c7c063803322824f12326c1df077e0f0427281e903ce3f2481f90210c8a048486785f90ac215f46598229007a066c0278387005e01ac32682a1063a08647b085ef04221f0442d90e526be0fbc7f4917f1c2d193673c903f2042191465986511f360adc3268e17049e4ccc7b0826118751936328931f193513960ef90cf0bf2163c2b0857d196608a41e0863b007a066c1df8651075a013c1c38f291e5a3cc479986450d9a37940908e3d09ca00bc32c82a11e2249c4436886f0f0221742df923f0aae193232cc06b04520c7410c8f0f0bde08443e0885b247e193690f8f2700f237c2272ce3d03e23cb4322822903be139424f8cab05923c7c8bf8df107de345a272c0cb0892038c78892711aaa197415b886b10de32ac3e9885d08c2119414b923f196232dc91d812d0dfe139441987e28c77077c86785f90c763cc48c581211bc918ee0f381e91f9240cc24381211cf117e62c787bf03d23cd22fac6cd1e69167e29b853509ce127a277ce430a69135626a8e9303d23b9a26ac1ed03c23cc2236c4551d1e07a4766445583da3c72220c25d00ee095a21ec04f070e1e62202cd01211a25f4863918e87b307c40f58efc87af063c284854c873706449c34397821e376217ec6c705f905668fe8eea81ef16dc3d040539fc24ec4703400d801a077c02983ad07de3e4c1df83c31f1e3e6c2ca80f710b21ed435f8eb303ea10f207bc57f03be4332006c053075a0fbc7c98d9107e23e641f48f91080a3e6c1df8f971f1e16541ec8f95094e0564220807d01ee0e741cb800d07ee0f5c26b839b1042115c23a847b0c7639421cdc053075a0fbc7c983bf1f1e10147cd8f9707b23e541cd8f110afe003c7cf87b5001234fc75940f7873603dc788444188aa014c1d683ef1f260efc7c784051f3616547cb83d91f2a129c1f48f9102b20f6c1fb839701ef1dfc42788050f6a014c1d683ef1f263e5c2028f9b0afe0efc7c783d91f2a003c7cf864300124a4c75981f1007a03da0acc053075a0fbc7c98f97080a3e6c2bf83bf1f1e0f647ca800f1f3e129c2ca83e91f22159c2fe8f4b02b2135c1cd8f11239e097c96587c90f82200c40f87ab073a003422b847b1ca2437c0048eb282b30fa47c885fd0bea159c1f78f9302b2110422ac39b1e21110613891ce873710141cd8f9a87b310147cd805307de3e4c1df8f8f0b2a3e5c1d68d9107e23e641f48f9109ce056406e80571f3e1b342208081218a0f642b783f708e211cc23a84a5072e200441784d488830fa47c883f11f3236441f78f9309ce056406e80571f3e4acc7a584051f36014c1df8f8f0b2a0e040c581112182047c239846d1ca23ddc32c847507fa21ac94f443d87363c42202c05307de0f0c7c9439b9f2e190c2bf8053075a0fbc7c983f11f320fa47c881e90b2e170c42787c10efe4f147a5808324ea3e3c875839b094e0fdc9528f9481ef35647bb405789223e32029c3e91f22015c040807d1b22062c7cb8083003a014c2bf83ef1f26043c2028f1101ee225a202c05307d23e4402b808307aa3d2a07bc1df01ee0bcc0fb81f51f1e3ddc75983b30da60f4e8ee800881ef165c2ca8f1105e63e3a02bc0f71e220fa47c883f11f320e7c02983ef1f26015c0048eb307aa3d2c2fe90a7218a101c1e943d583d2190c12393c50f861f34950405780a607a432185970afe0fbc7c983e91f221eac3d687c10f024f142e18f4b24ea015c7c743d3a0f64a24111824d067507661308b5681ef014c2bf83e91f220fbc7c9864301ee29e475940f7801207b41798f8f0b2a1eb43c085c300af0ecc7cb405387d23e441f78f9300a63c447cd80570b4a021c12381fb01ee007404181d904e2192c2cf92b481ef014c788804d01ed0e7e2fc84ed07b903de7cd80531e220fa47c881fb0b4a07640ed80f704190bce2018058841b4acc4be83d881ef0fa47c883f11f320fbc7c98f9b01ee014c78880570b4a39446c884e709da37e47ca820d080a111c326935d0bca16347358eb309021e0a106c4ef09da16948538c25088209c432690770ec20bcc0c54057880e10fa029c0f71ca200cc1f78f9307e23e641f48f91032a015c03e840702b20f6c85384e70ace3d2c6fc8f9500a601b41c28f8f0257011c3c287c92789015e0df80571f1e011c095820d1e960fa47c883f11f3217f404192b91f2a4acc27690c507ee167483d928904460cec1268eb303c21afc3d5877f262a0e7a106c3ef1f260fa47c8812b080a0fdc02b8f8f008e16741c0819501ee39440198f9b1b220fc47cc806d07a619349e287c910061e141cf80cb1bf21294273820c87a701b41f78f9307d23e44095840507ee015c7c780470b3a0e040ca80f71ca200cc7cd8d9107e2))) (q (q (ReplayFast.packedGroup 6 0x2edc3b686b50e4a39d43958ba307422eb408484b5105a209c3f48875266a46da395c42720391c963b6819101660e3426784c9174e2eb423083a109362e8c2808623084e204a374c1f71a011b96853826e8dc3067401580088d571bc43b886a88d3347dc774857f1dcd1a5e34b86990af50e5e03383968cb30d8c1ba46478862297231dc6e90c8e414a2e1d06b20cd10e68838c56872f0efc1e08651009e0e1c1cb84e50012005c012802b06ea3694086837d02461d3c3ba8cbf01f6455435285c306ae16d421c8b7914362edc5dc8b6b174e06341819356887310e49078a1c8b87194431b8439143a02bc55e8bbb170e12de21b879c872f0e5c234c74f06f90e5e1be804f0b5e444c68083870ea21dd42348015004a02e43558375072e3a6c0c5446980c6013c2d79113211a34040ce8387005e044c8d48122813b019c04e4405818e47ea04ec09d007a0efc1e08651009e433c659855d0b1e1bbc1ba93b5049a0d5c1be874f0ea21014272826f08d210e42994405870e34041cb84050d56035c091446989ca455431b44399c0a3f5436990710da2191482c41d9a5be048a04ec1fd196607f404e830d2119027604e8253049e076406ad30304dd027606a809c8757319485340d583fa0c3484680d4813b013c0fe811f024207641df83c10ca225f412d90cf0aba157c2b083ab1b4a0c348f48365211a0a74272800904da18dc01281811c0a0394230846907be43dc04e440d9ff23a8a0ecc1fd03b2433a146c461093d07660fe8d01001200942728573007a066c1df83c10ca2013c1c3855d0ac2444c99f810d0242369418680d5081a170c1bd917f06ae0d940ec8637051a12dc24f88850871170e32880250e9e1d343ba8373067218dc2e183a11e7a12f231bcb6b17722e145db93af16f1170e702853309922d541408a188a672d641408a1c887b133c2618bae88732d4c1408a16881b037c14e835706f61d3419e428d9b4a0c3436441d98aba444c0158025002e19441c3810d051a08bc6de912b0ec210340ec428d8aba444c2b0855f075618dc25e876108d21c3a06ac1fd219e157c2ae8cb30ae6093c12683bf009e444c004802b004a005c1e0865109ca0e1c0868121224236941bd843d0e9e1d4406a8227026e062c061822f881e076687b86e481ab00943288273220a030425e846108d214cc1ef8e8721ee381404ecb99099e2e7a018c24d2651002e118800a801307641df83c10ca20eb4027838700123ccc81185970c8e00c47b1819f03de3864063809d1dd200f4017808321ee2a1a04ec09d137900c60ec80091e66165c1df902309ca0f041d6826100623ba48fb89bd0456213c42c90950f6a42840d5403180123ccc13081d9077e408c32383c10ca213940278387033600f401780311c32031c1178659149500c61c3804f033600f401783bf07821944999806716ad00260ec83bf0782194402783870c8600240188229048e08c4122828d26c637dc7ab819b007a4bbc994802f0dde03549999376851b0efc1e0804f070e067c0f78de31c2600f4994802f1c06020c36990f71a4a06f437741ef833e013c1c3803903dd00c600481d90c8615fc1df84e5075a18ec2cb85c310ae214c40b885d0872067c0188ee1051a48fc76f443989ca076432180090c7615fc1d685970b86213c3e09095001600c4752400b84c217bc7da800b041d0a361df8ee1075a013c1c3936d261a378c87280c71d4a10e41fb90a68063076427286430afe0eb4004863b0b2e170c429885d109e1f041df83c10ca2013c1c3819b007a00bc035828d26da01dc42886e1247e4f0c01846e1a01a33147ae428d8c8615fc1d685970b86214c42e884f0f820a3470793c51eba020c87b90db20190a3603586430afe0eb42cb85c310a6217491f828d010643dc9418e0c851b190c2bf85970b86214c42e88590fa2213c3e0828d243e4f0c6fb428d8bde37dc063828c8c7715fc1df83ad009e0e1c7948f2d1d26066c01e802f0c761724429885d247e3c9c9b680831be23c3c2f7921e8c771b4c3668f1b1e6a15ce0fe925880130764321857f09ca0efc1d6804f070e0904004863b03561eac3d787ad103221743c085c90b861b2c2ab859724de18447948f2d07c20fac38886cd1e4e3cbc79a936d00f2015c2b981a1271e0f747958f1108ea135c953463b870e013c1d683bf09ca076400480390c8615fc1e086510dc23ca42cb863b0b8600bc42780770f823d7413090a48dc300dc1c3804f075a0efc27281d9001200e432183c10ca21b846c38e3d0c76430c01746e18482190c1df83c10ca20eb42cb89bd109e214c84a885d214248fc13080310c77019c48b40318072013c1c3936d005e01dc7ad4009848215fc3708009035637c470780310b2e26f44278853212a2174850923f04c2383431d8df68dc3190c2bf87af0f5a21743c085c30aae165c9378f290d3b0fbc6f841d989ca0efc1e081d903461a746f49021207e385c06386450d7e1ebc3e7828c8d3b0f040ec83bf009e0e1c01c86e1005e067c32890211e6240fc7b086450d3a10c446546e180ee01e48108f31207e3d84370869c8dd34084322903e8dcb1ba45ce464d812a424a0ecc04f070e19340cd803d005e07648c9827304da085451641d9877e07641c3804f033600f401784e50dca020c03b90f700ce1ba65a782811425) (ReplayFast.packedGroup 6 0x14843e68387071618c492091e90ec61d3c3bc870f121e246449089151216247405a861d1ae61be41b6812d032220dc41f884d0f0e1acc08284c112251c3e290838908860a244f089c7208a26e2318c6310e1e0a0c49f470f851218c631888fa8d4315d42b1838b0d461262250c50b06ea15d42b180290ae2006c1c4838b06b20d8c112909324621a8c250816110e6376c498450d86ce4562285c6a10a1614842ba8023005215c42b591230a1a18ac3bd908b06fa0ba6112870f264e0ba413881db03020624413450da246142c3508521004615ac41781db21f61432417c50b005248e42b886a110ce0d64112882f04dd219e014801b01523b0a417c82f01351a86285852122460c5c2864681a33e07e4993450d8aea158c350802900360e24054863710e626dc4df89bb12621434340906f048e386a285c36319aa49043bc912302860d8c288939b0a421f341c4838b16da413c22184310a16407a2edc0290036029c2ed48578dea13da423cf071d760aac765482f850618c2416c02d004600a42b8856b264e08940a081db187a06240c2837d104f0bac8cb482187120e2c95d47ff8df61b822edc38910e6176c48688010f9a0e2443989b10bb6238c41089b9085247a441389930ffe26fa410c38910e622741bf86390ef6439c20c8821045247a44c98827100a26fa413c56300360d94851825c90432434400c2831261176e3e68389100221cc4dc862b0ef621048cf85db087d206e2139184900b470c3ce86209003200440248178eea0d6c1bd4805871221cc4df8775235920061c4880110e60a1c49848018f9a0e248f48873132626c447184290fff1e744b247e98a3e141c47547e3810e4e2a3eec09327151c861a587208f9b18d41c383890182105a3e5c6bb10cd1f0e1c3838b2555104631484108a4304d4901450b8a42142c4f245118a22239a31bc38910e626ca288d1d50a22060409a89cf070e0e2431b8413138241144d9463793aa14440c088c5070e0e2422182810c6d1cee060873c8dcb41f41bd46378e7a253a288c5750ac618dc35489d92406273c4d991d50a2227549c98607268e41ba31bc5750ac64e4c353873a88db0c4c8da440382220bfc0914119a61e3ba2004c119001242341dcc77b027f0c341be40098232002409f8c65262e4e3217ed1c118ca4b4a08cc00902320bee6d285e68233002409f84f10806318c027838d0232319423692d3074e44240c0856904de31d400b803b05f6084c15082fd042615a42ae8da50ba618dc351844519e2396c1dc42fb8012318c027813f08da060463a803b0072005c632910904de0e9c2d58569017213c46d282fb053e1b94319909b06f51b962b4855d0eea111467886a323663a245974119809e0024034803b2382423408c8d4c8dc743cc5c543b994162dac5b080af03220ee2300c5af058e397a2d7c5af1c720ac471445af855e0b2476044f1807a468a236cc65221209ca20fc76109e21f2a201c00909aa47048468119009e01a401d8d4c82bf3b5c0f48e90827f00240278d0100d204fc0af933f1b4a1b940b942dd84fe29020afc0090b5e057c9d34173807a13520afc00905ba002498b85a324e616bc09f804f00d200f401c80151a02107c6d282fb0ef647549a786530682088c20c84030f86376c6528125124e21cc0af846d1442289451b8173145111b613e8bd115821db486a441f807a00e400a8c6304ba096423686e30dc904fe6d2804f001201a409f8533083e2edc5a185af0dca4e9a09fc009027e4cfc3bd837b0f9a0d6c1ac804f00d228b4329803d007200549d385a3262e4d3c30092730816088c6528ddb26aa2cdc29a88728f9b002409f933f0ef60df417f8d0105f628b40278069007a00e400a821f274e376c2d88a07166a2cc435a8f6e8f9719bc23847bf86ba467209fc04f001201a401e8039027e1e861b1825c85f7043c186822f8f7e0bea09fc009009e01a437285d3071a04fc50887a10866106450d85af239904fe004804f00d21b942e9803918c60e343e687cb086a04fc5fd840b045d1f362d793a68f87102c5fd46e580724d3c3e1413f83221f2c26983b907362ee49b08b6b107620a43728abb24961e745d9813f17091f2e5c8828116991e865088a1f141627d43ce87a1141e286c1ab91d48f8700f412e835719051efe2d586c724e51ee6186917a82e71ad40b946e5994a062c3728bac8f43063c1dc478582763bca1dcc76f0b6e134c1dc478395621e745be472b955e2afc9d78aac8e4b2df49d78b948dcb04147db46e18a3e063c8e3446d8bf60cc4113445588aa3a6423645b389e212822d7c62917c905669ac815887a3375c1e844e596ca0a2452c43a18b661f721cbc6bd248d07be3b886f0813b319461286e48013019c1df83c10b5e18ec6d286e103de00241cb809d077e0f0432884e516820964109830d07411ba62af928e8b5f16bc39283968dc300241cb86e1009e0e1c01c811f0dd200bc6ef91068dd30e5c0e286e90b5e1c961868d028dd30e5c00483bf0782139431d91e9061a0efc1e086511b4a0e862e9863683df02741df822907420ffc8d981c503dd0e860338009072e0c3484684e518ca0e84143907e874300241df83c10ca21394632936680130efc1e0863b072e1ba400484e505fe0f041df8651071a019c0908b5714360c346d28b6b16f2)) (q (ReplayFast.packedGroup 6 0x1de4957827719aa248213bc277275e3354485427793d62684675911f068e0b6a0a7c13f0aea0b54016829f029e23ec8918317128625049d7892f02fb0d64372414f812e1f34014801b0712110c05490f7050e26e209fc2d50ac615d4016829f012e04fc0d2814f06c6196492087790242448c351815f9c9e397a0a7c289127d04fe01182d50ad6077c0ed8575005a0a7c09f816302ce158c00d81df214615d401480a92482448c3bc8b6d0d4616bc0af413f83be158c00d90a3012e0e243d081191001029604b810511de029414488d8824b048471a40a5862a025c08288ef0f9a239421488df0a02158c0148571003604944798817276a089484988db014a376a092c38b06fa0c5c1ba874f11e20d041818277099244ec474410585aa041409291d111b104963bd85712736422c97f93270d0215e2082c77b004615c42b581df03b618c4011856b03be076c85980970f9a239446f842723aa0d0497f82ff030a14046d288f1020a09dc47985d3084104161c3838b099212ec47440f181220ba404b85010ac600a42b8801b01e20414092814f02ce0d641b182252126376c09f414f8ac6006c0a79093027e0c342ba8563132225841a79393062a1a8c4c789070d06069476d414f8aea00b48f4837b0542053c3bc939b02fa0c344c5417da23e20e4438830d132226044c786fb068e45320a7c10912c104fe186892c824b19642b1801b212615d401680290ae20dd40b38359044a0a846ed8109125904162ba802d0ac6006c1c3838b11c2237c91391ed061a4bfc47490a311b204148f482a10211041647788f3070e0e2c46d81a50c123bb477d84a71dfd03c63ba9123027e2382048c2e9094202448f480970f9a03c405a89cb132a36940828967275e2722078c09123d2025c28080f1020b06342808575005a369415081050212263c4c8896113021d9434186fb069647ec049898282130c34087846905f1041601683890716049409481271336260427f830d021e42fa078c7cd23d20e241c5836f01e2049409481271336268c4ca84ff1b4a1bd43a6896313420d443b286b5229a0c0c3418889110621e442486d70c3a16c48cf899e81e347a40c687cd029e210c6d2817d020a042414982831b4a0d2c1a980f12772259a1a9d3b913910a4e1c3838b097626620bec5750ac61a8c1b7878702fa1e6c3f387f30526268c4b18351225205344cb80e722d90a4e149897f13e60c0c7844293911a0dbc3e6825f06fe1bec1a593c7064e4914148829312ce02bc3b286b50e4242f43a5861f1959053e1b791e9031a1e940828109050636940a7897113324ebc4ee42838f86277a0a7c387071612ea048c097012214040a780931261053e3e68933016a250c0c684270ed24e2a048c0970f9a053c28080910506243a048c091031a109c1418389071624841a991c310721c049e38d8912161c2c48a414fa3a2025c28087cd050e02441c4838b138e27bc20e8353029e2784385899f0df61b841189184829f0634094814f0e0220e46b9441d883a26e2265c1430a6912860a182e90052006c2e980a50942158c01485710036424c40b82251bb5128604b814308421dd48d6893f051223ea210d2ff0eea15c421088170d0110863ba80290ae20e241c5837b06b61ca4112882d193a30f204bc421113e025c46684a109960c8c46a44cb899647a445b879d115d132e3e690f08943025c466877b084200a42b8801b114e0294250822506fa467c9918dda8943025c46684a110724754210889f012e23343bd835b11aa470c20c90e68943108444f88a709960e2c1c4870b119204a428087010941025e04b8da511a1132e1a688ae812f1dbc2808421113e063c3e688c3084a153441f861d070e0e2c26588b706da025c453850b109a1ad435988b3244e231a285c6fb0ba6235204bc4cb116e1dbc2808421113e063c3e688c3084a153441c8701012e3eea265c421113e1f34461842523d2229c1c583890e162324094876f0a02063c2a688390e0222bc280834d094335bc04bc097117d10863e688c30a0215d4016842111660dbc2ed88d10eda1ad425088cd0c3a1094285883710921bd435088b706b2132a285c76d0a8e132428546a187120e2c37a86ff255e2322250c77b2246422c1bd84a111a918c69cd908b264d176e18b85630036428c3bc80290ae24904845837b114e08940b38dda8843108487d88d0884322bc1c3838b244e231c35984c90eda47b445187cd11860c1c1dc88cd084a16e4979854685d30ba421083b91166176c6d288d10d6a10843b687cd118615d401683870712448c410889f119214248ea834126620d6c45788b705221fbc7d083fb1f49176e210877b06f623546d288d108421dec2ba802d0ac6006c1c4838b0682128438591e9211623243f4889f115e0a7c3519093031e1a0c2898f0705663ec2250c341116622dc07888ae8843369421084a10983019c5b644a191a2108446684a10b72019c45144a191a2128446284c120711286466876b0f9a230c30e838b093219ec250850b8f86231a250c38907161324359904b1b9a4bd442b88c888431f3425088d1223a233445d85b711861084222906089831464281889f0a422322250c02300360c5c03442e98bb6448c17483170d42142a174c4a10a4215d401180290ae215ac260862b0ef64e6c84582e88983) (ReplayFast.packedGroup 6 0x3c140f18fda85ef0f9c17b84c082c314440b0863687cf014c1c5841c86a711dc73942e9870e0f9a029c0530f860ba426483531b4a27aa1a9c7c305d213241a98da50f860ba426488d080a7014c014801b014e059c8ea42e985d23d3402942e980a6059c17493930aea158c0b1852d08d1034633280d08943231c21389c282ff05fc09142f7898613244eb414b939a13344d340539b4a014c2b1801b21461f0c03389ac80a7014c0a582f687c70ed4803437784ba09641ab822686a70a040488da512b50bde02984c91b4a26ea0a5c38707160d4c17b83e90296384217bc38707120e2c17b4353870e0e2c81684a72011052e2538e0a80a71f0c02989cd0167133c2564053816615d42b1814b0682014c6d289dd06a623a40b2846886a7277c3b283890716132c3858999136a049c86a88c680a70d0428080290ae20e241c587310a5a149c24f88e913b626d4073818f025204641f191830eda02444ee835b06ca25c4113893706320ad4153805282974e4c4ee835313be1db40a54353a7260d4c474871113ba15d42b189710d460d443418fec82970d4c474814b13690d4e25093930aea158c25440b38aea158c05987c306a60ddc47484a105d24e4c25444c1939a133c4ee44a18a5a0ba64e684cf05d10e5e26189d886ef130c05984c906ee02cc1a984a1072e15d42b184a901664e4a254c0ff08d10e5e26480b306a612842968396894313249c988f087cf13041e2435387ce13241a944698d4645b21a9c3e70f86133c3b689cd136a063c0a1850107120e2c0a589df0a6a1c2c4cc88f50696491437d83528297231c29389db025214041c490d5012610c40a58971058a04621f3c0b301224e4c4ad91d513d60a04468439789860dde9c989d686a71fb4073888322da19ec38f42f7a01e129c7ff42e9a7262772059c7c301660f9c2ba802d0ac60ba41a989cd072e275c1bb86a908d20bdc1b882cb09c10dde397873107ce0ba41cb89d7139a15d4016837709c20a7c18986bd0dd90dde1f382e9072e275c4e680b306a626cc2ba802d0712046416582c105ee0ddc6f9439787ce0ba426489cc85d315d42b183970d960ba48b687310d450ba61cb816505d2132447442e98166125c1cb82e9024215d4016829f09421b447bb44a18aea00b414f8f8109c20c0c4c342e9805a039c1a0857507120e2c186810905424cc417489df0e16276c289818d118d0e5e1cb8121072e45b439885750ac610a618c86a2872f02cc2ba802d07120e2c2548429053e0a8438582e913ba0e5c29a42e98a160ba42508547070e3ef415f8e6c89430e2c25384a11dc60e2c15f8e728a170e2c2858579094e40ba2bcc3872015142e1c3850b0a8e0b047de4547870e3b72285c38b094e12841608ee289430e2c7e1442981660e1c1c584ad09420dc424b84e1058210a2270c38707163ea42538fa2895b36944ee44a981660d0428085750ac60594294852d22da1a8c33d84a90942277c4ed876908da1be44c3871f11061fb490d8359133112a62ba802d08d112861c3838b05ee0dc415f84299ef2129c7be4371870e0e2c75c84a71d690bde1c3838b1cae129c72940b38a020bdc0b280b30f8625c2059c3410aea00b41c4838b0852237c150870b12e60dc409480e7070e0e2c457818d016605343cd84a10f0e12a4801437186e202444a344a19062129c25684e088530e1c1c58f95094e3e3a17bc42907ce0bda214c575005a158c39882e90d4610a4234c46d053d10a62ba856307161a8c3e589710852129c7ca4429870e3e3a1f3c475005a006c1c583e7250a22121f3c4750aea158c1f3434f83061d8217bd16d12d50ba624b8352857b1af417b4277819208a42b1801b21250326064834f04ee08040fe81f520663f1479682e9206e1bbc3678941015e0af42148fe685d3032413b81f51e5a0804819834f0ac6006c1749093085340d412683d51ebd0ba6064827703fa15d41749159226103460688297863e0a5c3e2913684ef09dc064442182660cda1a7c0c90ac6006c85180c90052006c10081fd03ea384c8198fc51e5a02a4129824f069e40d47af864304c202444ab42e985d23f9a082c1930b0e17b491a81ae8193041421080c9206214841c585050a2a273c20ec0ff0935032620e8087020a140421488af016610c40c880c8816702d405989670f9a251a214c41d0842058c7728429058a39d2214c41d0842059c7f3441d883a0412210c1050052006c053841d87120dfe81a901107d2384a082cee506fe24c421488e3020a10742108365137d107633d88e306820e241c58731137e14d49d2870b0df6264a082c42912ca0e2c20e81050242127a082c02d003626cc081810488530d8c49844218a3e40c220ecfc5058240da1bfcfe71dca259415c82c506fd02ce05988ae86ff3f140908e7486ef0c4c14f436f82420dd21a9c02d00364a121a7c2ff27750ba61a082db8ef20dda149cd4b03550a0e24f8731093509de2b1801b2145053e1b19392827f167486841058716409c81b40f183224e2a052c3870712104204bc30d02120ca41ba409185d2025c04880f1020a029409f897b029e0a24482414f812e04fc4bd850122460c5c4bf80af0d6a053c143892a829f1d9c3e689670c3a47a44b19255106e447a09fc0970a020e241c5813f029e47a41b186592246490417f874d0ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c3a8818b20f2043c086910703b915462e485510b8d07662d392e68037006c0ec469780361a5a367c01b24091aee00d936a8d43006c9b6468580361c2209cc01b02711a0600d87988cfb006c95446658036479a31bc01b25bd06e600d81b88c63006c72440858036021214cc01b053118b600d862c8c3f006c8a84601803632fa2f8c01b19d9176e00d8cba8b5f006c88b457b803645f22bcc01b229115d600d91148227006c089410d80360432017c01b005d15c600d857a8ad742ac3274563a13a4dda290c5212101152e853820d202e4cba2a3cddd1bd9148611f82411c45144e1f48f268a231a2c28b871e895b15842564023831e008a1b0c6b506c1142e1a0860089f31c1488844e1950229da265c77b21cd06b62c181ac898307d46ab40c980ee032225fc01b04be00648c944b3831e460a256c5690f1112a61148c1a88ab08a42f8442984a24382119c2330f8d10063b6882a86733e740068dfc829744840a542a58ed210020e1c1351fed052e66a814a829b1d3c1bc414b857a05342bb81a1033615949c982550fea1a8c0e1891f12362404341814b054a048425641c38aca15dc35181a103360ce415281c3024227c496789ec838700640d0819b033a0a9409086011d4e1a0c72781c313190ce600c827f12ed0af694c801885530dd409a812102d909560d0819d0f71070e0e08e90829706840cf834706a224240a588d6829b1dec92082548137044425f4019813600640a682bd0885026e00c809b038610a421382bd1195026e15480190136494c6f388a081370aa400c81a1033a067c92980c504da1d443ab8181067e0ce448b890906f6240404d924106ca235c3ce891e86730ce400c4429829a06740cf80c513890ce66f39252857b06740cf80c4855300640ce819f018a00640a682a90386232c21389c4855306740ef819b1d2a36943fa41c38032053421b81c2846f3adc76382a91c65070e21288c0829b030431a87da81370a1c04d40b7910e3b62056cf131be900ae1b2819b033e095a00cc1a1033a00643dc89488033369401580ad129606840cd819f12b200644a28291275e0c0c7ba8f491d5e25741b280b71efd040e3fa8454816f08dc492401992b200ac00c80ad129606840cd819d05fe0c544a288fd05224ebc4ae810312aa0c8c49281a5016e07a47464103815a252c4ac93af12ba0a4447e802b0032068431c85b90fea02dc7c581a506ca249200cc019005702b44a58945068a0d1c015895c80332514081895d0d06256418c89450206257434189590032237433d80ad129606840cd819d057a0a944a483630522249497f89550c123dfc1608ebe82070064015d12311b9006619c895d0eea0df400c833912ba2514056894b03420c3418a894911fa0a4401581a5124a0d940908e4e805706840cd81211c51006600c8959067225744a286850cfa02b44a5889b0342066c0ce819f01ce03a416580eb056e0b0c7588e9f1d1a3abc1b2830d062a24944a481c311f900660d0819b128a006416582b705860c647574019928a050c056894b034200ac0cd819d003205340818319260225241488e29058239320a6c14d0a3a25320a6c33912ba063c33d8945015a252c09381a1033606740a6879f0f3646843f683192602491c4a486bb243625444a98bf30a4e0b0442343399b4a25643418944815b06840cf814b11ba15dc2b28945015a460419c895d0e9a0d441bc84a9024210a4256c1a10336397c76d44a9928a1a0c18c8958815b06840cf814b06ae24940cd819f015a376a250c3190d4912667e1847b1cc111de3b6809e88d30d9c8924421943a132450c441d8b4a07ec8ae43e7899e2e921e6c437085e28aa1cbc18f0a3a10c43ee42559e2609521c5c4ff09f21c1429b42778eee49e2064c251213500a6148832080471464596401b804600a400d80c9045202a413b43898ed2152a1c3c30d0eea0d6c1bc4179896605e48bc4371a08640641f48e1a84ef09dc70f43618b7a0c147b742f785fe0df2174ce271c8a0ad4725414b86b2108208bc34b2311032601180c8814b0f343be4053a16220e2011c7c3004500b63ba91aa8047029401180530aea158c1c584c3099236944eb88f10932126c07380af0d4620844f1802d01230d04890402d9aea1e7c8d08775235a02444ad8575005a24748c880b3131e043c18682f526624562059c301022d0296011805307120e2c47480b3139a126424d867b01ce25c40c780a50d36277c28f876906a24e744ed870b13324bf447a91650522261a052c02311d202cc4e6818f0716014c24d897101ce12642ba856313ba1a8c4d6876d1042276c0948509014a460c1a685d3126d029620c82e9014a1282011c053071614841f382f70046276c4e685030296058673b847b2051052e17b83e700a6008c0a580670a42276c4e6850302c2261c4898971060204840298fc682c3019c1b0402380a60f9c0a18023098605821b0d30101224642011c46d0986014c1f381430aea00b401185630ad6006c2888985098e269403381db12220e1c1b08369132e0a844b590a3126a0a440d28370870f0f9c02984c7134a14844e78397083a1da42838053070e17641e288c5083210ec0c889c1016a1f8c31b441d87ce26cc0298521139e0e5c28384c7134a019c48881430a22158c1c489d5209a181c7a08319226a) (q (ReplayFast.packedGroup 6 0x36841628cf484ab09546bc41f983f24b0217bc1491b6611243d184df07f5095612a86091019095687784ab059236820e3c2f709b20ac415782ad038e188c6bb90ef0955071e6b88d8504aa071a311c5730242356a26cc4d91a5a13641598d7909b20adc304c5731b71171e0a48db30e6214e40b3853489b3171c6b182f709b2182409090ef1aed09566cf82551b09182615a81491b66150c17b8b1c89b305246d9854305ee071c09084d91b3d171e6b082f7024236622a0c53b087a05da14acd9b030e1d7417c8d91083a150414a45bb85ae0a9c14a456b894e11a493f92608a1b36441598d628a0f09540e344dd8e3214ec29e92d31b4d136e2838ab888d3129c87544018a7a328a1fdc5390a761dcc96a87771ad106d66d492e91b1906962db85bb1579060e0f48db482ef14ec1f38ba882d700dc7f8414982921d4c1bd924106ca18220a4c1b5030610040bb816b02921ae43af81890ea614e429e872915922acc3118adb0f32152c2b58273034a06fc6be83fb09b910068e88148836b0524397840109b614e435c850d036905de29c86b908d206d40bb850d8b8e14348558d788b8f171c2818c11034a2e6a2e3cc0f034a2e62286ca8d029105de0bb84010292136e033875f0ea614f4270843f22be3672234c177030714040c191bd01fe14e429d81c5163d10060c382ff0a1a478c2344285803a01a20dacc990a0632520bbc16b02921ae43978609036a2c640bb86b923a21e641838ab282ef05ac59286b902921cbc30481b516321acc3b68539162a2b248e88799156606940bb834106b62c043f78afb061a32cc6bb41778c121ca435c85010eb21d4c39b89ff084e05da0dac75d080105ae29c86b90a1230440a1872f1a361e7c0a481870eba10048e887991a422e6c26481a502d6360c994812282d704040da8d8282931ae43ae853902d6039c14281430e521cbc30487990e96171c284818f1a3e30441a684010292348400385b105ee420a0a4c18f0eba14e42008d2109923dcc41c87010292049c671835b1b45136615a8d7688d31ae429c84d8850b0a140b586b90a021d6429c80ff08d2136626c85170a06348a26ccd190a0e3452142c6b90ea62b2458b8285235a2aca0b5c6b90a02060c29c84d902d61ca43a58691162e1d6430487530a021ca430e876f02ee1cdc29c86b9162a171c397875d09b60d6c580836d0dfe10045e38b1889b71ae40c889fe88030c6492341778a721ae458a85c70c121cbc33d869b1632132435982f70802451c91184db02ee212a17bc75305ed1a46280818309b205ac2e385390d7218246b1872f0a12051c348869b1a4213246a946918a02060c26c816b0c121d643a987328c131ae429c853f8f3e2c6c2838b1489b3358c28084d90e724b843cd853f0c124b8c34846098a724b8429d8767225a15840e284728a7f14e435c850109b21ce43c392dd227e14f429f84c90c12061c694831902451e7e284851f1a451e6e35c85390f132ef464f47398eb21d4c39981c51a8d1a466ca82b31b05136626c85390a7a4404348853f1b7d1a4629c853d22021a4226cc7390d7214e429e84d91a3e343460884250f12348c304c609088637123c4c5010eb211a405547399b921e243ac87530a021ce439992ef1b0211a43d3879906b64b941598d928f331ae429c92ea8f131ae429c853d227e1e1c3048d13084a110c6e147879822141c60b47779b960b2c6c047738ece35c46ad82b51abd1d9e6b58d97056636123a5c425162e142468f472f8d7214e4397851923611cbe58a850316211ca635c85390a7a34342848b0e8e1f196c32e870b9b5e4b846c846b98d7236dc1f28da88d7314e429e91011b6e0fc46a845c79a362c922d9c4cf22e5166618986bd26021bc42d291ce8aef13b42d9456d8d724c4a2b2ce7f0596397215ec07f1bd509562c68598824b02ec05f85f0815b162c3738d5c805743643854021804222ac015827d003100ae0158019015a0a0401091d112ed02b601088aa80572404010c125004202b4015843b0c52194c3bd80ac824b4744056410385963932056c0ad04aa232c6d288cf02060af445087f502490af608182551196369446780ad0342066c15e806702423b2445c42bd8406040e12a8da50aca15b408192cd00ce177a081c19b033a040c45041258342066c2dc812484ab0af400c828104aa262215ecda502960064140827913d224ec1b2835713da4ebc4ce40ad829600642bb8565015a171c1408279057a24ea2e3c14b003215dc2b288cb04f6229415ec3651b4a1a8a056cda5005618a40a585770aca1a8c056872d0876193c8d685c681ef0c0c07b40ad8aee15943b986a2805702b40158431084e26ba056c8c10056106c45e402b815a0af438788b50e5200ac46980191156095445893af119e0c5c13f88a0805700ac452472984f60062387c019050202b215ec0ad00320af4140801904f6229215ec357029502b615e872901590af615e870e8e531c3c0a58363057b1dec8d682bc8e1f052c00c88cb0e1e23b413c836312751c3e465814b003209e449d836506ae27b44bb879d1339130e64684c31915088e04185fd04450bae17586c88e133b6c15b8eb08deb02fc01746e58322404a0e1c529038516660ff910e87331be41ce83990b320fe44478833237d1726067845a8b8f15b42b285e48b4f) (ReplayFast.packedGroup 6 0x97c00c80b7045246b4030877504860dac8a7847d05fa1cf2121c25f0032087419782428d2300e49a085a7235919be2228cf12365199e35281990a4113f609c84fc8c6f43fc31b43ff818209942228cf107fd19563698e1e8c6f10c454742479252374c1238e368c67436495541998c66066454b82871a71066631b8287033232aa31bcfef14b118ce3398633154a0a1c6a046338d0e19cc65e828714c118be04a8272816f335405b82291965188e03d80c28c273fa41d98fe28c13019c6594531a14e43da1c5c38b0a61090e08680f2816f090c21e80b68bd3007c33e423d830205b2116c15d01e502de11e822d016d17861618e328487090c11ec23d048208ac7ac823f087a3822286c50d1fe509168e48b96845b08b41228eaa8bb707dc8e745c7823e0e522cdc11f01e50af603d82bc8b330e5405445758cca03ca2a2c0d7005d150e0108541821a048a29fd1e5095514f63a7875b0ca50b0e15f82c31df101be03780ae8a7700943674539810201f417143138d6a0c4a286c2cb1ccd141e0fc829e82831c140a044dfa7024d2a037c4d300dd13763bd823a8987130c15f82a71ca9130e73182b31ef512ae36f8c090992300a23cc13b026f04dc0174155807e046c1ca8479014e05540254481a2724072228c6cb0ce6133c28b906486270704182845083df043c079418386261af43b881ef0dda173c2eb85dd0d2e060c317859888fb3294030866482bf057c3848e2c88f70ca486b447980420e5401f8601014d11ae088812280ab015402880f288af1604848443d807208a49844425892e41ca20fce771ce611f473e441b80fe03ca200c6fb06964e92133c13306b205a20ecc2671c01000e00181d8857b000c15e43fd80064d321e8c00307a10fee001841e8037000c00d43f9800618ca1e9c003250d0f2e00186368733000c88c43958006375a1c9c0030cdd0c6e001866685ef000c63a42e38006430214ac0031d0508ee001925e83f3000c8ef41e5800647c206ec00301b906d600185da8097000c0254193800646a20c5c00322b5061e00188928307000c2ba416b8006430a069c00301a50526001876081e7000c0c540ad887a2ea2052c1270df647ea036d2110a7d001e02681fb2389000e6d88007015a1d4c29d875d000612ac6da90ef098e134c6bc80af0dda0c6c1898b67083a07846c34003800602b429d806d00df1324646406d800e02b43a9875d00da1bb4057406d815a0c640574003800e060c3a9875d0a7a01b43758277262e0f0c17b8da71b5a1514056853d0006100421b8a5680db001c0c1853d00da4c5c1e182f71b4e36b42a28003150a13245488d108007001c6dc870f1a8602b40a4853b0a72109420d842707f236a497492f71b1a36dc6a88197047616142f7861310b6218442f87c10efe21143c68865228a166c1ca839300061a4c0938399153501b60038db9015a49946da4045898e34ca003c1491b66061c29c80071aa2011409184971a6101160a48db30f4636bc0568573024235e46d88d63019e11ac01b8d350f2a1ec40378db10242358c23585731af202b40a48db30f4636bc0678d350f22206401b8193000e354497b8da9070a14ec29e93170b161b9c6d384a71aca115c6c885e9194201140524007829236cc3d18daf000e125c6b180cf006611d40368385015a061c09180f50ae61e443ca8d7910321ec40c9877d008a01be6da80f303ca2052022c0451b6211d40a48db30f4636bc29e93171b4e359402381f8800f05246d987a31b5e02b40c3875d0a7a36c40378d63000e4c5c2c58da702d617a4090829505f236443ec841d1006207c6c38d65099a11a20b5cdb1029236cc3d18daf0a7a4c5c6d384a7015a14ec373816b19521334261416b8eba4b1c1e18d0b1b5901be0568db108d614ec0a48db30f4636bc29e806f262e369c2538ca880df039c6d881870a7636d407984ab00de2fb409180670ae615040f28d7880df36d425583cb01e602b43a9875d0d961bc40b585731af101b6037806d036909563d687812525071e2648ca8831315842f041839b7211ac0a48db308f2358c26f8dae82ef196c1fe40ad815a060c12a880d0ebe06240fe803125f6361c1388cee815b0b8c0df81890ebe09cc0c180ad04aa20343a9853b0eba07f487780311b6a1bac0bb864f03d209845ab8b5916aa190c2648dce82ef20340c18507015a071c3a9853b0eba14e46c78d8b25aa07f4877849f1b6a1bac0f4817685ef0e046d342e3815a36e440681830a0e358c0e384810e1507e66c881f91b0d060e0c18d671ac5060e17b80ad0a7a039c3bb83d303064c5c24f82e3094e36ec1658d7a85c702b417b877708f614ec29e8d2b07f633e41e18a9305c50fee29d880d09a60c6469942e3815a0b8a0c1c1830ebe1d4c1fd84190caa13660338cf087f702b429e8067151a1114171418383060f4e0568dd10596360a0c1c1830ea602b43ae86eb01ce0bdc24f854085c7371c1658d7e830702b43b38255101a06240ef81831b0e013417140ad815a35e42b9880c815b02b40798db503ca0fec0a48db30f4612ac6a88daf1b620f4c2ae92ed1b6e369c35f87b308d10f4e0e38d9107f6354412a81491b6602b46da84ab01e607942c183cb0e62357436583d289570eb426e40ad84aa05246d987310a862034056850c87f7171c12ac80d04aa))) (q (q (ReplayFast.packedGroup 6 0x25495045f984a217e22b7d2530d9d12b62b784ac8dbf02549374579804215e2145c095051517fe02185fe865b19d41964693849e1a4a364c18f0fc901961e0938880bf019402f86c5804200ba35cc76b245d003e2c0800e845708ac79b46a38ed61c6a2f9c7650e45092e125879287070e0c2f9466f868e482a14cc1a10531199e21390828cab417c81a43eb87d63f1a327ce3d05663c42231c02108c501fe03d807f05c518c661b827d14b1187e0cc924e850b0054142411385f2291408945438a86321a113c2590bf6089a2ffd2970ac2428a289c51307d207a43ea447f88fe40ba1f5cfc107d63f2a2fdc259065209722f4c5370a6a13ac24f45e186be435c141455b86be089a09dc0250276156a2d9cae90b662c2a2eec7650d061b5a10fc56f0bf6087c0a444638af6118a2d9caff161a4ebc57c454399e6335c3ce8b068a432c64694879d19cd140e6848b0b27823372271c07f044d120681e9187083d0b3e8ff82ce808b1334269804488fb14dc274849e88c3202412c42cf859e145c28c8b1a87f34c5c04d432d865a0a721f3c76d0d0e248c2d943b1876213342678c0887c707bc0a9917a876330042698c1e820b0e0c08243af82724dfa1ccc481073240141d8903287330ebc1f142c3822a118206ec631005e037430f42418a062c9a069c10d005e034c091421f8b421b22105c0af09a6322a0ccc5e105860b0474040c987fe463205bc5a10b4a0fe406480c4812b08a405b80950482082c6d28c2707ce0e646ed8543145a4d4c0108199043e0b84079807b017a08942f8835b0ccd087e1cc83e71c3e090410582291b4a0e8404a86fd06fa1b443ba91a70a41066611480b7012a09041058da5184e0f9c1cc8ddb0a86179c51693530042087c18682e101e6066403d8224843f0df409191e100c6042c087821e87330254120820b1b4a309c1148a2d26a602dc883889909c60c3401c841d085209ba170c1850cae09ca120c229145a1dec3298095078609041058095045202dc1f385dd1bb61dec1be8da5269e150c1cc80c108f909062ee83e704523694516877b0ca6025405b820b0772376c17084dd02920f0c9a78325273e150c12045dd812a08a4516877b0ca60f0c10580b7045200e49a082f68ac700e4034454380fe4cda271c0390a85087e33486ce8417025410f820b03f63192105c20b07ce138c04a85dd23a219ba105c229145a087c0108095016e441c44c820b00c20432271c21f23a202541f384e3045228b410f91d1012a02dc0fd803900ce09bc3f8842889c707ec0338c650cdd0f9e114905d01290cbe6668cd119862bec40d8a64843f369404a822920ba474405b8a2d043e376c11180670fe20f9c337939f065e105c6529388843f474410f44a98eda45dc91e447d887e13848d944638bfe15c2230c461097511562318534887b08ec87c44398b1a440a1f3c09504521fc46fd43d38b161c9c1e9431b8b160c6c351439386360e4c24f4241994a1b2211fc7550481025611f80950452091c99f4279945a193a11fc23f0452091e51693a6847f369404a822907ce158c18a91ad0e9e1dd413c843903ea4b1411f824725f20c0c341858f26e510e618a86fd0caa37a2170c5fb05c10f9e04a821f816e08a401c80210ac60c548d6877504f2091c341821f060608fc087839511321502120c5ff07fd08c62c786ee843f02dc114821f04624bbc1208f5304563b3a120c2411d41087e854807706b2087a198cc5d1892317c9d78c4085c30cc4110423fa0ea08fa13cd33d050e09ec5274247a46e4d4211fca6904f2310a056c3e70159025e02a81d4812b08a45168229012e02546598271017208a452f8dda843b09bc13880510bd1061e02881da812f02541148009145a4e9c0c38097061a04248a7837d0e9e455413281ef0e7a01fc06f867d00c600e401e866e830f08a45168013274e0254004818700d212a401c803d047d061e1148da5145a4e9c04a8009016e0e84659818706b2448c22a914f09c61a0c21e85210dd208941e280b90d71061e1148da5145a10e404a93a70b6a0e84031825f003202dc6f4845503320dac3ba837d07fa387c08f81210d9a091c29080ed0e4e0b840c386b704e61b3c05c80e5044a11842b3847c833311546d282290742018c516801304be006405b835b0652087419784e30cce19f408686830be20394290812309220dcc899855d0331004e00e80128d833b4475782b71c551af600483c48bd3062c0ed4095a3a20252009c0130bd10e5e28f8aea82f705ec1cb46978d6a0c0c8b7464d9f3a0acc73d423f9c3e14ec11f8e0b0766385a317cee1076a3b9a29dcedd07663b9a233c1910dca1d0c92142fd9532296454b8a67275e29ba0ccc25f00320874198802f0292039423084670d91025611482fd012a0662118cf5504623f820ccc03d03ea1934137409585fa097c00c80b7045214ec34b8c65007a18bc8498095030a02e405e855d0b1e0d6c18b837d0e9e019c1d3844519e24ea435d85f1097a12045f6819920a91ae639e84428b8741c42e1469783ea0bf229dc53b05f91a4e02093088a7700c405b409584be0064849855f012a14ec112462f807a07d431790928d2303748ab447d804a042c84d80e502920e4c36443ff8d8a1b042b842fd84be006405b8229062a08140e881cf00ce0ffc348866f1bb6) (ReplayFast.packedGroup 6 0x128c24f939b0a6a13a42cf877b0c56467c0a485d50726085c2314277a49a09da1c9c64b0baa1734251849f0726167c29a857108c6117410f482f823e1e7e01c879e88c717342ea83370a6a11f4231482da7364e9c19b857a8c67485c31941cd839a3192297ca37012a4cac615403f807e1662015c02b0a5d061e61e818704dd20ae9a28c1c904f0254597434d96662d1459893af16850d0e1a68343155d20867e682b51eed1e863d080ae903f3b440f68fde82f705ec86a40c9a39e032492b47ef815e132461c47898a4213246708b130f3a3472373c6e7234d11563c48bbd0a0a32e219bc4550a6d04de19b9161026d1e862648a5a80ff01fc2f8400b83d2002a028c0510fdd1c4e29487a08bef125c5e04545834215122d3c7650e2511f6382847c833b06742d3421f8bee087a1e9c72d07a50f9e26783e68953134c25445c385fe170a120c2411645207630c861b1089206e9619228902b47a4299480d812a2f4c51c82811859202e1a28b3281bf0a7c06f829c8e4702546178bde879b0f3439144b9a5b212e2404c31522b10d265558b2f06922d7a28bce8b0a2d0f361e684311469200691087ff80c61fd602e802e8deb1bd45c48345157d1fce6068fcf0da21b4c82c47f18886109c30f475f8ebe0a6a27fc4ff25d51c1e2648c9689ff141428e8af0882713fc3838c8e875f06041d784128e772af42648ab68b53423439d85a88fdf09940ea46138c263f9a3f4ca53191e0a0461945898b123bac2c08ee68fcf008401782bd0f851f9605d84148fc739941658fec89ff10cc21a8a5c827304e427f47dd842a1f0a204c04f077e10223edce7905663e6a3ecccfb0b7233f23eac0bb0d42104a3e6c6b518511f2e37f8b5b17720a0450f47c5941a283c9d78a1e8af325f42bc80590aba4dea3b8c77109921f12015c02b05390eae1d592888f2b1e5416282ad1ca91cae3958abc8f071e0c5ca47c795562dbc3ff8b5e8f8b2814552879d14e90abe1588ff51d0a0abc7d647c3897e09b231bc6371cce3fcc15b8f848f6f0a243db47b994aa326c1408c348e131c245bc42b185620b2415b8f86856339641588e688f6f2b7c13e8aba8f670284051802e8af325f402c857924fa09b231bc6371caa0b247d34637855e0ac474044278c6e109a3abc18102d119e6137857904da1d6c3ab84bf01ae19e219ac4bf04e10b9617282e7066a0d3c07946f586a21bd2175c33d05d51d061578e328b5334040ea85a900a2105a392c80b21b2126a37ac347155d02ee05d86f48e0f10dc52942c7858a0b1c73e45f58bea3cc233ac67523dd0cd607983350a2d16262c4858320811a1600f92ac808b01145f64647893e43640af450d8ebe0a7a0ebc1d70e81062e0c5850c87a32bcc65e834b1901075e217864683171c9477c82c91c6505060ae83d0812f075c0c58707012d03262ae85670ad24a5c064409783ae075404b818b003a007c0a044ff8d0a13fa3d3c3c7272e02ba36aca1d141a0c0c50541b1802a06c49a783dc8d1f1db4988876d0da90ffe1ff9154837306e48b4441b80f6106a180c68f060202bc1828bd48f4b28b432940538ed2014c1c447a396de2d7c47f89030c422aaa3d0c465235d136e28f84da8f3f0e5405343f19f963f1c1f88e028f372dbc555918516bd1e665b18b7f15661e745d047938082449a0e3c0af099e071a3accfcb1c3a3f02376c09304951a563ac86ec8d1f2d0c5988303165d18d65b384c9015d0c06183830117e1071e0e380ae8c43188436444578f6e115a13ac635018209d22aac5a5103912e634a85550d1d0cf685d908d097212ec2d68dd881bf037c19e45178ebe0a82120c5190a2e09021a9c3531ce912161598f8285d30ba43c982b305963d3a1a9cee505663e5a0b0c161090a0d4a3cacf850566399a392c2c71fa514362868ed487db21ec1f6903b07de385210bc21707fd142e2ae915c82bf142c0af4489a6e23b82239c4a308e6127a00cc0950031056e0ad80f2847f1d6c11f44818aba4692054c0a70cb202a200cc01911ee09fc49d447f96e61c945c9441f8902107c244847e8a7714ec77245138a263eca3c9ce9f1d591e3615982cb1e311e1e6498c79230a2ba23bbcdd51cf60fa47374773812a49da3b8ca7114021e7454f47678b0647740d5476186ca09723afc0df01b603ca2dec0af09d62d842dc8c8e89d716f485b447389d611ca118c03d224e08c4867422384460d5c944475d941610dc5b544e589ca32aa213d0ff150e109c6874759886210bc50d475581ae466a3a9c75316d6282c1408b468ea71d4c13e828918751d4e52e827f1475115622a849e8e33025438c474b8bf64b923a0cc9b086e295239ecfc51f920ecc7de400d9bde003478b4739a39214c2386c70d25651cde8ab88848e6730941cf81488e5f25f48a7873a8bc7159c2af85e28e5300d401b8dd489c704cc2714723879a304a38dc41d211a0f1238cca2b166e0a2460941898ad20622190c32117111c3e54184371a2d1c2e04a8bc325b62cd20d2c1a5165216f455d45338dfa14ca1ecc3d90e811c261408b488dff1bfc13f8289149d1bfe551827d18d11bf637e827f0512293237ecc6704fa2a82299c533176d1bc631684148ddb2e7421b8a128dd709f41448c548dd33cb40f490328a47148c41e45118ed21442007c3b3001d1a060a586808d9f)) (q (ReplayFast.packedGroup 6 0x2cbc045808f8012485a045c2ff015e2d7404f939b0b79014e2368b5d0ada1fda002c143002211d404b80050f222d8c50584c703220da407f8449019e070c02980af26ca2d9c229808f16de022c33d849e811f1a6c296849c80a7131c5b18a0b085a0da400880970386033c0a18475000a1e4440c81910a9220ec43c80ff0eda014c22c865b011d014e2638b6314160da41c78052838711240a18475000a1e4440c8a0b03222da485c85c90386423c3318341241a2dba1c7c42d032212c42a4883b100e0eda029d1230286004423a8097000a1e4440c838f2172014a1c7cb6f16c6282c21684c703220da42a4883b10521acc25a838f0022025c0a18475000a1e4441c880f120623fc22980530cfe21141e4860307e5025e07f84c71ce9023e32f84530db2100c5b340538286004423a80050f22033c5b184c714160da40c88b6f0116198c029408b9032116c37c805380a64834303834123aa2daa008cb63141610b4263819106d2152441c8871101e20ec412880716ca025c057808b08924d945b3844b089a2da409a908f16de023c00883b6811f1a24305848f25a24e44073834124b5022e04b80af16c6282c21684c703220da42a4883b1052022c3fb84a50ada11bc8b28b5c81172d8c5b28a0b085a131c0c883690a9220ec412848b01ce025c057882926ca2d9c2b6846d16b900465b28097015e11249b28b67089e0eb45b7876916c6282c21684c703220da42a48839101e20ec403883f120623fc1c8838f095e0fd4045808f0efa00441dd884f0f52170437b86390c32111c6d5884c87eb2dbc5b18a0b085a0fd4303860d0a0a2daa04bcb6316ca282c21684c703220da42a4883b100e025c27580950a0b4e6c59743698a36141428a8b6f16d22d940e18369104d131e26384d3015d131e26387f796ce1fbe004809a886b0c64057830d16ba1ad417f8a0b086a06449b484eb0646209a3f1c185007216623eccde107311e86026856284ab160c12a84228dc304848c641ff83fe449a35bc4e72565155e35f824b0f5a155c9484669812a4b5a02ac0550cd11a1637d834b0dc116d660c8d0121a514363e087f680bf110402f44f781f24ac2163c2c70bd1134635582a088bb2f14609828114550e6e01c82f6870b43545ed42e58076048a104c11b07950706172850c837f15842ae868521b905de86c9249160902ce1c28176812f13441dd400d9b4a2b4c56486b715a21dec0068ad50fc60dea006c6b715a21dec4fb85b50f42082428085150a0a2b2c5678705012e00343159121043a06fc1ad914f073613dc264845d1599025e1048505159e145456586b715a227dc0c8876d0f4247ac1868acd22b213240df854e801b2b0456189f703222a9c3b687a1158a025c0e0800d159a13248ec80b2801b2b1456180ab08be11749248ac7053a0a4400646b793ee16d41448aa68b6b47448d68ad10eea1f6456a42098eea46b43b687a113ee06442a685b523aa06fe41b87ed10764684561835b158e0d043d091d125fe0ee455382ff158a2fcc90d86b524a22b345678209037e07043828acb1582149c22e86b709f51f8e3b6834113ee06443d0851b0a9a20ec41c887910e22b0c341914d0e861be48e88acf154e0c1c92185dd228e2b2c2d88acd022249345f047d98a361da43d089f70322153441c88710c0e1f8c1a087d925a21fbc56947e38c721f8a3f7c68315851f8e66a85b48fb318e43bc91ad0b691e8621889f68f2b1dbc75e469d9e521a7479947898bde08423b8c771206107262ce81c88eef408c80683e5203d1dc69d090348e8300248f2440988124e9a39dc7410e76287a3a0c711274e47546d283b9141628743e2835714591cee9d385d314591c1e0a482e707f900d601a81aa8d57005c00f80688d1b012406140e583020392338c76d0ce110ce5f48bdb182a305c9d78bf6885710ac2198bfc8ce31dbc61545e98fc63b4a219c42f180d10ae2158433182517665ec8c0b17ce4ebc5fa41c984c2011c0e441cb8b2e072a2c8c18924cd16063a186d6893312647e244f58d561bba1a7d2b30b51020620b808109ea0d3a0d2c1a515622c2c2dc8b088ae32e3490387d8869319cc9858be286870d241a1880b154d13d627a83dc8a3b0c348bd91550e9e19c41f183788987130c8208585207d130e2bf85812085121643b903288c7118c73d433386661d7a231c2c920850d361a68b2e872f121476942f985f2146c23142f9872e327a17ac2f505f216b48e74237898608da289c3b31f1d13a684c8e1707d24052251ce3503e207b436042958b020a52231c51d15ed0e4e781906d056a3eba19bc5fb253a089a14ac6cd0d1909de3ca8eb70e823b52123ca131436181c50f40e5830a039405d421b970a2d2c1408a0e842f086c12b41b9824206e4123821704ed091e0dc8021048e09de3bd81b90f49091e251939b1082194431286270baa0cdc2b842179e7e21020dcc1b90786091a0dcc021042e3cfc1b281b9274d085e13b877b2736128c0108217052a0c341c94295804220b42c881b322fe475213bc5d904ed085e251849f273614d4274845d0bd2167c3bd84190042085c8d691d5061a0a541ab90d9072620b423185130f121c1c05745138b221ddc1b885cd0ee20adc289873b012637f2289c00d03d2144c6ff45cd8fde18d413e87a088c70dfc3748798842f) (ReplayFast.packedGroup 6 0x40ca075ce79020a196c32e902b1f3604ac6a286f301563d840358229106a1eac3e080eb0f1104ae07180211cf20b2c0ae81670276012c7f4802f04921c5c8b58be2820b00dc082816710fe3fa2082c2cb006e35140558f610452353c92e810504be164c1158f310bb63f243689032816f02dc074d01507ca40e205bd01507d23b9c70b80b701a3055473c40b7a02a0fa470b83e1204202dc7f486931ec208e40748fc9057604ac2c781410e22056c7cd80d1205619ac24886a882b70b6c5ff41418b1e1a4c7b080410336050418e831f1f36428c93692e5047e036c9784141a26e14341aa413b8a5a14ac33b412ba02a0fa470b83e1204202dc7f480e91f920aec8208fc920661bbc93140eb863a435a074cfe90d263d8411c8041033615cc0fe90410b8e03a43798f9b02ba06d4025839b1e6200bc1d683bf19a6038c81990070f9240ac401846881d30b24066865d052d030e1298374816f094c99240a786b64eda044c0390fa901460ef87b6802300443bd8279077247546d291d100221dec8cf93a70c52014497f8121023e02dc053832306ae022435292fb0ac2030c074888506164e148fc40e985fa18c413e8330818747541ab92ff0022047c6d291d100a2048405b8323273608a439d86a50c7202b43d183c7206d02de9d386290ef6467c05b80a7872a00e4346815b014d02de9d3877b233e09e431283570112320c92c92fb03721584355847305ed02261ab8460810313245bb8bb1275e2e0a028c011249a479400884090ca10046061939b25fe0ee46d28011011247541ab808100a202dc06ec1110f3d02de1dc91d50ef6474497f8da5002202240618357273602040288251016e021c11485b106820bfc057863901ba03a430b8653083203ac63f8a5b15de25bc4b691d281d702bc841818f032227ea074c0af0f9a03a407540b78c5602dc0c340eb98fe2bbc1b686fb024e0a92074c0af0eca03a45af8c6d1862132418940e9815e1d943e6925510ea173436e40dd95ee2dbc63b8a61196a06343b684c921060c4c20c90e7187d020605785b105fe47443bd867b1922128418d845f0c2e18ac31487cd01022bdc5308ca7196a063433340818eca1b5c43a925518622d7c13e8a5080a303a40408da5002202bc8e883b9087e01442d48c6501ba03ac6d28011015e134c1bf40eb96c230cc13e8a5281bb321c5b18a5506c231c2028c0e90102192c06180891b4a004405791d506824bfc17f91d10ef601442c690a3221e17940d884dd09da15dc07580dc80a303a4040877b23aa030c1ab83b90c9610649cd8089002247446d292ff04b2081c1d580510f0d03ae2c690a3221e179400b85a107f6107c105877081d30f0c04040dd993e29542338c94810303742ea877b0ca6189487391d501860d5c97f90ef023e320c02e808081bb47443bd86530c4a189c87380c31b4a4bfc2f2858d04b20af41bb40c3812a02246d28011015e47541a092ff05fe1dec5f18a230186119c5ee80dd0c560c6c0dc40dd8022474426f40c39b4a004405783b917aa288c8e880c3165d022600891d50ba6448c1ad809515862f5c093808881870d845ec40899446369405791d506821db41c24011a5fe04848ea80110ba647446d2877b01121c9c2c5823b0bca0f0c3d24089a5fe475400885d306b647446d2877b07721e94325808901d6106c1708111043e0882044c0112246174c97f91d526461dec1ad83b90f4a192c1fe8095001a030c38891d10c72155417480ab01ba39f40748089001238c2075c22507864d3a044c381032e03747cf8e7d01d60acc2a38e9d1e1a022409540dd812a15942c285ef0c22216c43187c10fa204ec06e82b7056a389209dd3c50d9e07842a340dd9d1a1e3471d40c3a3aa00442e9835b22460d046d2877b0772106432583fd012a00345138a37144a0a447cf8687145e13e4519876d243643a41eb4011a1de4bfc090877b01ba192c8e891d507724bfc0a083fd065a141c00881f9065204ec00f821d018610ec35541419b4a1dec06e864b0636056206ed1d11b4a1dec1dc92ff216a43bc09080dd064a1aac648829f09c23a2206ec77b216a4bfc08f812121de194c8738da500421754031805d0af60204335866d226603742e381410de503763bd83a3216a14f401080dd005e1ccc27b84ee810342d487386530102171c06ec41b04b21e92040c0210d1a037202ac47f16c101461d6934f064a10fc32b85a522a6015402885a9211a106c10684f305d602021b4c4bd097616ac1d3435d9dc2160c810430b88ea1cda125c2cb208108b612e855b04b1070e18a8204838329ec628827d172106d60df90ce82f3216c43187fd0f6a0f3c30741718b0619041f78f6504950536207822d24d504e61538f9e825f005403c813882270c2c0a6811281ff1c2450640cf81b24df204fc0211001025e010816d02e201d409780390fe9022e010835d0f7e45ac051810c800b00145b04053804206d2008c1f9038100165b18a0b085a131c0c883690022152407f883b105200140298b6f011610d4235408b81fe2d9c2b68b5d021e10d40914053875a2d8c2638a0b085a004407f819106d2152441d8829000a014c05788371062022c5b386b302f22da409a852907364e62045c3ad16c6131c505842d002203fc0c883690a9220ec414800500a61da443c846b012a)))) (q (q (q (ReplayFast.packedGroup 6 0xaec0a482f105ce0d7c16442d18e6219b435382d100060adc04a84ab05a71dc403642bb9bce0aec33684d085a30d7c97e85e080071b1c0a492172176435c398866d01c6000c2388f232375000e336872d0e4e485c00186c70292068434f862d1bc10b2697e812285770d7c51642b7a2460adc1af80aa856f19b48918f00856b0f741bf403f823600fa08ec11d07950526396872702910a9629c821e847b3b0c0aa823c854725f42a540fd81fa15d2119c021077e00e408686f3046610fa14bc0d925290a4e2bf8013219909e600990ef03ce07ac74942498786111a120c06300ba18042a040eb8dce1cb4075423f8752103c65241af85122982077c03701de06ba098c1690262027a11dd28b04b108e687b806c846f39b41d98e7884670084205804f0ae908ae08882e50ae908960088c5b148e02541448bc916a6174c18a8cd518be30dc32c835715ba12dc62442218b62004a10fc87300d9040e360911b056a040a10ec2410a12146428f8d36841b147c0c791c30e064f1a105c2a7057e39420fcc2c11cf907be04a8bc314520a0460341d19802300c2878c04832b00ec6a440eb887a1c9c3734015802a03aa05bc8390e0220dc3f680b7278d01b60ca831500d9064e20d80d280db06548e8806c81d700943ee406d832a46b43ba8cd51b4a03ac8f6809500da47a41ac8c1518260f345f48c1717b6003491986b50606470c32191750bb901b60ca91ad0eea369407591ed012a10cc0ca91ad0eea369432c806d21ea1484057406d8cb206548d687750ec603ac8f6806d193631c464f81d718f62bac35a8685238618f45a8406d8326065407591ad210a19643ba87510e9a47b4010827304de31941d580bd040e109c221832f00c219f427784fd060601b47e8419381d606540f791ad210a19643ba87510e9e47b40e8806700c207ec33e8cf1088e150c0fc8193073107e630f926d046d07be8d6875119aa09340fa826e832b03ac0ca86cb002207bc38c865923d24ed41be874f043a4c84106820b060e4ebc34181f9231a043c8aa821f1a7e3f3210fc21f0ac24a5c091421fa2e2357440f421d8d2a1e620f7c1ef00220654075830d0e3247a42e981f9041608349d79320841b2a2c1448d268417326c1448a5483f3333c1448a6483df06540758095166e174c18691e9034b2e845ba8b7f275e2d8a0cacda5173e2a2414480111a4903ae00880eb032a2a1c3758b9d034a349c3dc81ef1a7a2c5a0f7c1ef1b4a34920f7c51f0ed20d440c6868319aa0d5c67286fb024e10143ce41a58ba603aa0cac0eb032a06942e98c58834b06545218289169e03ac3dc81a51a7a2b6a0d2c4b7188e065e1ab8cd4832b03ac140827f142606544ff819706ae0d9453687b9151613643ce4197850209fc66a8a12832b34f4075c09508b902de8cc8326816709a428b40138022077c07586e90166048473c819720821354659803d034a36942e98195016e1aac00987c30ea200c41bd419583be1d4c37e86830dfd02de02e83ad061a4bec84c85610abe121c00490071e6216740ca8381196600f404a825f18ca47a414e8f9b056e19742b584e520561f9c012846507be405405b85ed070618547b0871700623fa20eec2d521b10706008875282e7077c0b941a58afa4bec2c4419781d615cc26a417383820a2416e40eb816603ac0f38fc881d73cc4059c1f103d23c6c26a81e9016637c40ef85730986048400481e90dd203ac8bf81731e663c942fa8e3d1e6a3c7c2ca84870e2e0b2425c85be82e707a432185b91e8e3c8472082c9028b369405740b383d2077c00480b301d607a479640eb87663c92059c0b303d205cc0758f1f028a38f20b9c0b306dd03ae059837503be021c059817301d632cc12d82bd032e027c00881dd00a2084c0d241dd940616e46d28a04834b0a245798b030ba60c346d28b2b15fa4ebc5944197a5f6157c03482f700220dec18c80490ea2069413984e281d7025412e8a2d001a05a49108681026219f402e80110e1502ce26a81e903e23c6c0ef925903d2002401892fb0afa3c3c0cb80eb1e6a3cb479286430bde17d41c08595076616fc42787c1108a02cc8a2865d1e560c7486b8f108373213c005c7c1212a002a0d8ca99152a181c541418788821bcc12e41639bce4e9a075c03101d63864877903f1ec607f42b99043024239ec0048033201240d41d986cd02c63ccc0f4826108ae14920b1d2fb0aba15cc82181fd036a45747ce82d51121056e2648ef682830eb48d186128277093c2fe870d213d04ae16982d105fe47ca082c73f0b01004e009806881d316540748767109e000499c40eb84a64ca2074c59507661712068c07d01760f6a05bd01507d2385c01c8071a02a03a405b858701d6410404a807101a239e401b82c505660afc7f48f9b1f9217e47b0866d02ce068c94d92e521ba0c7426a829281a3058c0824071a02a02dc075904101d2161c04a812b1ec201c42f6813b01a2068c2c38095025602ac12b8f61006e06bc3d587c1041e097c1308f310e621bcc03980751e1607bc92b81dd062e120209dcf6100e2161c0d185ed02c6059c73c8fe904ae00dc1198599038a06bc7cd87ab0cda1f043c48cd3063a3cc417682a28257008403b8d452192050c0ae8e79009600dc01781af019603ba082d29b084903ae80a80e9016e055473c80eb090e) (ReplayFast.packedGroup 6 0x19c00ccda502de18e45168095267e0e8400c80eb0992133c2698b3d1676023c59a40eb803202540758b3301ee006404a8a07032205bc31c83a10ee610dc34b8b310d060474186837503a20d049d2800c823b025400c80eb166605bc31c8773140e10dc0c883a10e86047440b8b4522de48cc17f81d1001904763a387450e86025400c80eb166605bc5038eef107621e441b8639074219a42d380f7902e2d12075c16f012a0064503863907421dac07b80eb0df62d14891800d024e03f686a806c81d703ac07b836d02de025400c8a071dde20dc3f686390ee610dc0c883a10ed64cfc424863d0c7e187434786b916720aac9df897c81d703dc0b780950032281c77788370fda18e43b9843707424cfc51687430d661ad459e8b31237203ac093812d001a2cfc8918b450cde47ac59d40f7863a05bc31c8773003202541a1834703a903ae00c809502de18e41d086b516621d0c3568a071dde20e4438883b10f220dc3b981910ed603ac8918b450d060d1c38e91f50cd20bfc36d40eb863a20dc0c88343061a47d200cc09502de0a2431c83a10b724cfc00c8a2d14460c1c0758a390d0603f400680f70db621f443a883f0fc20474512830d0329047604a86b5275e289c845835902fa04cc1ba828f23c20b7c08e817502da14041c440f7812a05bc144863907424cfc51684c9099e134c07b40fd812a05bc14480eb1472288c31c83a1060e16e499f8a2d11f22f341f384c901ef28a407e808f146103ae04a816f0512288c31c83a1060e16e499f8a2d22461dd440b800d06fa289c1f3830d01fa28941fe80f7145203ac26481c7146103ae0b78639074216e404a8289060e448c00683e701fa205c513877506fa0c345128291224237047d58a3301d613e20ead123168905be04a816f00222d020b7cda5012a05bc0088c2b03aa2f7c1838359001a0d6c6168a2d179a23e460384c9099e308c60e808f267d07566d2809502de0044615922517de0c1451681d5185a07a40be800d06f6082499f874d211a0cec0c08272841302541bd8bdf0e9e23e48f284c9184507a61478095002207546168da5185648945f7830506f62f7c86c874f0d0644ec61191b7215e35b20eac81702df004404a816f001a448c6d28c2b17f230b40ea8bdf275e0c345f741d5812a2fe40b7800d224630b46d28c2b17be4ebc5f78021145a4cfc0cacf89041246d20b7c0111b4a28b404a933f07422fe40ca881b03aa05bc26784c909a630746118c07011f023c0e341d5812a28d449e89391b4a0e8417f830706fa474c3ba8c2c838f044400486c300c60b0c2b7419580121cba0b7c095146a063449e89391b4a0e8440d876d0a9e20ec8d0887902de0df43ba8c2d11f218820b7cda507420254186877317de11dc0f4925081fb025441540f582220c6487683f92745006e00d822f112a45742b485ad0aba107486784f5020603d40e383d88037048400d80fd06fa1dd429b40fd824205941ba401b809a00ec0348121023600840ca80fd0036090433280c900e60d640b741958242046c0268195043a0bd40ea421d832a013401d81210042097c13d86bb01a60cf40c0826504d603040848da506fa0dd42aa915d0e9a1dd42ae85670b264ecc19f84fb219e0dac10e83df04520a1c832905b20923db4831865b0b0a0e0a143c0ad038e211c0f6839284f7065408d804d083602e40848896845f043c6a6422d877a179a0ecc1eb057e069a07acda5015e0df43ba874f0ec60dd41a0801111fe240c5058b6b0eba2dbc0c881d115560a1c28f91c3165e20dc41c883f06ae1fb4380887116be1f1c9e3811706da1bec9228605011a404c38f828f0cba033407a918d0f2211ac40e87cd1099040e1be87750ea236941ba8011236a040c8d3848122ba004c0ec81f9a67e0d5c07f41d9a50209ca081d1b51b4a0dd4008810303f20d5c0ec832912fa08b20fcc37d0ea2040c8da8da506ea07e411781d9996607620fcd1b503f1040e8da837500224cfc1ab837d0eea36940fc810301ff03fc29987cb275e086a117c123030a09c41268158845b32cc3f841f9a5021d7a081c37d0ea236941ba80112502040a0ccd0ef219e142c0094103820643bc0fc804d0025040e08184a3240200241838199082a34ba0fcd0ef049a225c00941d98206025418041d183a20df43ba83750682369432c8359012a2d145a1834d1666043c37d86e523c62cea0e8c37d0eea1d446d283750042287450f8a0b03a21f14507810f0f3a27d432c8a0704f628247c4801a83a30d5c1ac8a07211227d20decbbb16f60c0c5b741a188ea1a4444241839bc637541598dfc82a7000c6ae4149812a391c73681c91c79051e89180aa81670afc0fc400380061cc41ad8f148007000c5168149224606540a382e705e2048a001c66d06be0a8406d92fd0e5a1c9c00187070245000e336835f0542036c012829d0006157c2c782b704b208b40ec80b2800719b41af829d000606840c186a680073694001414786b649b2001c73100060adc1694003800619b439881470e4a1a9a0a3c00324da0d7c336829f002e06f4194869f056e376c1d840038cda054c39880030576052417382f105de0b442c5869f0b1e11bc85682c922460adc1178195008a11bc7e281471c3e00346008bd901da07420a3c53b1c2640c473a82bf028e2bb42a9800c8593)) (q (ReplayFast.packedGroup 6 0x12428e804b06ea0934079404b94f200f403480490a3a012c027801f219e15842e98da521de004c09080df006203ce1ab87c301fd037e1bd874f23ca06845c784730ae241a2015c0cb007a00ac129824f00ce433c6d285d300ba0dd41bd855d0ac20c343a6875101be06640ed826f026e03fa005d0591e76002c7b5402b819643bc07980671b4a066402e90cf0aba076c09781210ac2174c015803d033600241e2841902620dec12d874f0e9a081c15e91e5005e04d40ea91e90676166c86c87550c46101c1c5821e826b0a743cd8081055d04c603380cb01e636940cc805d219e15740ed85d306ae03fc00a809d06e201b2040c16d010218d2097c5d306ea0df412683570ea209bc07f40f38196019c867830d021208bc2b0837501ae4652065d05d26521bbc821808f14f203c483480950956306406540f18c8603be04a80be8197025405f842b0c8641647ef8f45088a31940f782c301960a040e48722819728845df82d9095102161268084817f074405f800d224630b43b4801917be019c06580f9146a301c215846b032248f461188370fda0c5c1ba91ad18560d041ac874f0d2e1acc5fc8bef24aa042498d828f179e098c96440bf946a00646d2831506ea19c41a080be819700646d28c2b09a6019c60340bf82f6304a058c3650031002e2f786df0016216a051c0f90261025e264922322ea056a045c659062a025c92c802b8cb20c5404b830d06c6475407c8021013e110c051808b047a1d5c05f840726f21ecc3aa8561224600aa045c659061a03e40b2808b0ebd028e04f836323aa110c04b8659061a0c5407c80a3037602c42d440a38146027c1b191d50886196418a830d029e448c0be801318ca03fa058c36312fa067409d813502d1028e04f836323aa092204fc659062a025c00280f906c645ac04f87930d79025e32c8315000a03e41b1916b23aa053c11481430042025c04f80a302ba047c02e80f3005e032c05880c122460dec21384430e9e00248f280ef234e12040db40b181f20d8c0028659012e0c548ea814f016204bc078852d234e1af2097c0b101f20d8c002916b013e196418680a30042017401780cb045204bc09c864702dd04e607c814301df062c88680ee825f057c05880f906c6196418a91d5224604bc0b7813908c617a20afc0b101f20d8c002916b013e196418a830d0146008402e802f019647540a7822908ea05c407880f90286221486c815f03ae03be73880ef1dc105c688685910d3103c689184a0816300141b183bf0786106407c916b013e196408f8097062a0c3492b815d01e602c404391d5029e03e404b850122460dec00987630e9e47940788421048e40d20b7c36323aa075a0b2c1e50ebd04be0c581c0800b19641b191d5029e03e418a830d212e111c678812f02ca05c4002806f112a004a097c6ab06c605bc14d812f04ce028c17b41658c6e496413b4157a43a455207cc12101f20dd40b2815700a605541524027945a4e9c8e88438803b009c00e419f812a07620c0c493052d04be0c0833281930484064412d825a208200ec01d025d05360a690fc82970eb43ec4137829604da03fc19f00fd072651b8303144906764be834f18c905b6008816d033a20545a1419d80224dd20b6cb87173e004450e816d157a049c3ca90d5068a02ba0b6c019273614cc057939b176e05b48918bbb23d22e1c37d8347143a06445cf81878a363a5a0b6ca1d08622e7a0a4c76922c503762408de080e7043c8e88da500e603742238cf1008a4072039c1a30156043c0388155030e0bfc039820523a2127c1418da504f501ce0d180ab021e1bcc01c8155030e127c24d807500e61cc46d291ad09020672038d26b021e01c403686f3040647440a484470eb105261e1819480e30524379807500e600e42cd8fdd00e201b20a4c6f300ea01cc2cd814882c73ce47b48cc5208d052603685b1021e1d640338163088d043e055929b24d620bc379807500e60b8c0a482dd00ee01ac1148f0b1f963d8c73d914b001207ac0ec90090f561ec40e487c10fd63ccc108820f112e0c7412f82d5021e0bd48e2830925ca170a0a4c82f0de60524142807300ea0b8c16f414981561bcc039807505c601dc0358229105e49ac78581030b0e00e40aa8563075a01b400481eb03521eac3d687c10f02052417080710ff605b4172c8511eba400410781c904be001c79442e183d6190c2a882550da640120a4c009029208bc44b42df875a02ac114926b0de600e4730806d001206541e1807103da190c12a8fbc85bb3f2c15f8e7a85b73ca409f900085a74a5c09642d19a0e29fc1408c5281ff03fc0e042c9912e09b2161c0950a5d0aee0088446856f096400c42ab8e52378c0198e2e853f0d5c1b285b282030fb403640f7804204042f880fb01ed0a4637d8beb022d02de05b86c8850f0d24610427b8e6a32420b8c41302e103a625380e884d7161c2ab421d824a4a02104c5390be107a6087930683ab0174031847883a30c5400c41c7886e34120d8cfc51f820ed47e4419580f204720bac4311a2d05267378e7b0bda0522083c5670abe041a0b8c5bd0bce41420b7c29b0cea0a7a0b6ca1508221a5209cc70f086206c2099c6bf23b605c2096c2c1027104763ac806c820f17948e885de81ef106c19a4047808e16740f0810681d700e401e825c811f) (ReplayFast.packedGroup 6 0x18ec037801d00f6020c0fb927b1f824ed432c807904b2095c0438357016a0b0415f82a7204a39c497e8f92816b3204579820d197901e600e804f1dc201ec03c8fe501d6110415c811305320f42041c047038601ba03cc22304a208e2023c06f008e3352037c009003b007403780792042194431d802303da08842608ee080f30074037801100f636942e98533234e1f2c3a98683204901be8e8806f062a3f02037c2ff00f619649da81df003a02540338375235a36941ab874f008e3b8403c800701061cd40658f2922aa01bc14e81a91f261eac16b909505b501e68108399017a140a023c07b09820804129824d1e52408c8108e0f07aa3d7200ec01d008e472497d857321de1574812901d078a052c81086510c761b346d28d04808f011c00e803d016a449c3288078816b00f47e081f1224e408203cc63b0045011e00e82012002097c00e8399204216540ef81f51e52149484a884f0526408a012c1f51e5100768008021012a3b84012801d03be016c023902106ba0e6403c8fc1016a39c40b586bb203a406c36980e8816b408404a863b04a901e604a9021024218ec12a8e70808f007402382031f81011e00e805b004a0bfc023403784be01ec04a821500f200da023c02100f600e40fd8015021a02d201bcf5d10d2403200ec0111dc200dc7e081eb0046007431d40379dc2408c2c3825f200202540908e71006e03440238f2881a300943d0830d0e3500968e4802500f5032e2c39022817b1b4c80e407b819600640fd8019145a032c10080d104de09cc0c280bd00f6080c05acc6504be00847708f2903be3f0498b90010a4a1eec84a87d70f56067c738803b016a1aec7c985bb2035034600c91d1203a369416184d300ce07ba065d0232042194407840bb9c2e190c70c40b7831e02da058c0b1005d02d606b85450163106c3e140a7804203040c98274813f00ec09080210a72101c069409b83f20702044c5eb04dd020e3bc877504f501f6008801c80ef1db436b91750a9901d604a8645017d01be16980b280d701d400c8cab00d62c842e98d3b00ee47a4037879d19d101de03a8023152a09f4112407581de01d42e98d3a80eb01bc0358b21152a27444e98cd506ae018c674407388360962037c175152901ae04a808b1839018e04a880480af071c53e404599e2052c04a87f3181100ae8e8801c804b032c036401d804a0224124801d0032022c022401d8072080c0548079005600740b38374803b080401c8203015201e4770802b01564ed429a853702aa015c2c58491003a17440394057a216080403c8ee100ee01ac10181fb03be025430f81a90f561f040b1805707820b9202bc53500f201d480e847d1b4a2bd40374045821e43bc77040259b4a01b4124802504064824100848921ee02240fd80450a7201f40418e7104da096415f8722808b0924012806d21ee379c033810707da4ae41ed90c500b6080c0108655008a168c11f4045a706105410e8044804b01b4124802121ee0fb40318057002e00946d28c27218a0f6c95c91c90032026c0ff859b0242089c072409b849201b487b83ed00c6015c0128da5184e0f6c0c486ab003e008412080a70a6e027c2c5809a814f4ed400c409f8a6e08242cf4063878201942f185e7050a4ae49b2405785f6015c6d2818880af0924877806d21ee027c20e869d00ae175c2e79167056d015e036824921de19540448c2707da43dc8628489075a0084031805d014e0344017920905c6020c0f18e71046a05b415f81a70da2409480087ab00ae1dfc234901a813f0924877806d0912027c0038739056d027e980806d04920fb487b8021184e431404f80a780c603442cd409f984e01b4124869d0caa008490481e302da1b441ff858b27550226124842719e20f048e4800700da019c0318695011207fc04f869d03c2122204fc021084e33c4031808900ba0f0412480671b4a309c1d7859b017620bc04f81c4811333c402e83c1084e09240108089014e0924036920919e2019c34a8249084e0f048e4800700da079c34e408999e2019c34a805d00c6092421383c12392001c036802101f21504012808904f24822053d29b0111026e10e86f0812303e409e4023814e02445d38a1b031a36940b6809b170a146444088390e02008c5b5409b9b4a05b40488ba716d61a1c076809b175a131450d818d02861e5428c8881012e20ec181882516f212341c3844908964e545d9409b943606340488ba70a32026c5dc8b6b01621fbc0b6879511021a1c41d883910f21c043ba8b2d170a0d6c1c3837916f20bfc99640b181222e9c26684cf172203d40b6409b96d61da40488ba70a32044450d818d06a202c40b69365013611241c680df099a2e448768ba3172e02d440991c30e8a20e4438851081bf1b244118522816302445d3868b01da0d4428c8a1b031a119c4409013099e0c0c41d88390dee0b345bc87df0e021b1c09586ed02a102460488bb9014e02c41a88b6a816302445dc80a70ed2037a053c01901162aea048c0b12726448c55d879516d6024405380df943605ec5ce40a7868a029c5c24091a2462aec3ca8a1b0a4e2e745d9812901224352065c53104b1012e07c8d4880571ddc036400b819600ac02581fd06ea00ac53c80cb049a094c877904305764eac678800a809743bc53c8013007a369403485d3003e))) (q (q (ReplayFast.packedGroup 6 0x94102401780a2005c265807d004601440158009012100ae03b8017003201441098207012e1e6c37a801900a2084c206802f02060dcc1868088802f01dc00c805104263694015801121ae469c0c4822d05424a5c3198885002e127c89382cf17022eac55a80ad016d00ae00c805100ee084c10384190f361bd41478da502da01e40118009005602942648633176100ae011801900a201dc109820708321e6c37a80971b4a05b40158aaf0a3e470c919883f0c86026c01782ff020500ae6d2816d00ee081c00c8051042610643cd86830f2a1bd404b828f0df64b243f688830e3e14040158177005e08ba052c321157d00be028803b0a8a035c90c802f03a60c340ab4079a676014203bc051003201dc06280a504b201e497f40a5812e1bca03bc07700a1027e8f480d513ce0dd204bc0510172006410a8c3d00ef25f45cb84430039014600880971b4a14cc03e80510032022c2e987cb0ea601dc011828113ea0d447f48ff90c8648ca03bc077061a01f492b801280ef025c1ba405180a2025c8ea40519b4a14cc04f809700320dd404585d305fe0c343e587530d06014452589f9147a16e40c783510a3e1ad47f48077234e19147fe4051812e0dec3a780190ea6174c3e5837505fe022c6d28533013e0a2402888f909921d04630409f812e369400c816d1412004401184370ea60dd404585d305fe2aa43e591c306a248cc28f883f0c86026a04bc0970381026e341887d111604148a640978022026c00c836306ca0d5c3e58097013e27e413f8a02813f36942998683014a09fc53993af14d20c3453985b5013e2a72052c683147e4ebc51e830d0b6a292404fc4c90801025e6d285330d060c1c144827d00a2312c9d78c43031a09f41448da50a661d942e58c610a3e025a04dc019013e004401183630135027e0088da500320d941ab81f90f960c346d2816d0d06086c01185b5096e1084200409b95520a044fa40918832091200fc29b053a007c95b40898ebe09a41fe4087855a3942042c82f06c60742041c011212d008601087fe80d30084058406180420822024c0210191011601086a0808300842f84031804216ba017c021021900ae01584db176900b611b8e74804b00b41ba8a7921de004c0168025007a07f42b992fb1b4a13c4355856105ee00441bd912100161d3c3d391e508e500b66d28025007a29e4016932903fa43bc01886ab00261f0c008822f06ae0d9407f402d808243bc012928102fe00f4010801102460bdc652837d02161d440169093010a00f4012928121de00440bf82f7194a048c085837d0ea200b484983630eea0104223802f090249cc030402f8b3e0402016c0210aba163c0d99273088e1f940224025807a29e4090836f21de004c008802500d24c148518231005a0124126856104da0f8c04d402580b60dbc0908155007a008404182bb020208e40c08539005e034c20780250749020e00290ef0732016c00880f902aa00846f391ad088a1dd404f821f082e049429b406580ca4704102407b892a036404840438086012a020c253028e094c89781f5225a157c013804125de01ec0058429011220343918683058501ee1298317225d01d603a8fca80f307cc0da406f8c3632b2030c3990009015e033800480ab008405587e30455011e0d88004806f19b40f4812280530cdc12c8219254500160088037005200640238a1105022d3402a805702da1dac00c8281169a47a40028b6116fa2ac4093834501f9015e8f4814f061e2d849da86e30f0501566d280290032011c01b8a1105022d348f485d300a9011e0148019006e36940b98289008e47a42e98078808f0c3401b8289005200640b9865913fa4ed453f91e914d633c43ce8a52806f02544d48a7b017e26ac0148b911b4a05cc8f48cdb0ba6341c01b865919e2018c58440379a0a323c9d7830d199100a68e88037235a1dd466a8da5012a00a40f78c09018207344be85d900c2090a014c037235a1dd43b18cd506820c546d280210cb20d5c03781cd210a25f414f8207049a01e403d80571a0e34246658cdf086e011c014407b88261e1a02bc079031e008402b8cdb19ba330421b80470d2d015e28f80210f3a02dc023805680f3298c53e8a5314d64ebc53f406f9b4a0b443f4807900f61e740c7851f00ae0a4434193af01ce0294063822f14c500de8d68775062a33546d28cf1006e19641ab806f05a21fa403c879d00f727f4584828115b101e666d8a6b05023112037ccf1062a19643ba83570a061d8c01081df04be47b4842829f031e011c2a7883b106e4684408806f14fe341c6658cf71926337c865830324a22fcc3de406f831e01bc6648c6f198212dc531406f8a9e20dc35a86971912323c9158c78808f133c2d78cc719b2322c9d78cfe806f33c422291ad0eea1d3c18a8da5012a07bc5ec8a29181630249ad91ed03222f9c18186971fae037429f402b89ae136c2848abe804b007c08a8368803b0074012802b00110096328863b008e408401b8e0f00de01ec03c8ee119aa09348118f5d07aa009203cc25f0ff100de01b831500dd00de03d80c320423f040f880470c76097c77080371ce206b43d787cf051500de77090211f8207c4023803705820a9c8128f930cda421c31d922d004500de01d8ee120423f040f88047012a4eb43d587c1006e02a2023c0471dc2) (ReplayFast.packedGroup 6 0x16dc00b802f0e921924036402580da064402884310126052404a820d107221c4019802517a2065c62640258c0e147c012403380a202a40cb807080630cac98e9218805f134c34740258be6003200bc6830019005615f8e64801b001c2e98017000e00348f4835719aa0142006c00d14c2009405089fb238620dc3f6851f031e005445688a90ede025452886fb008a049c1a586850bde12cc03c86050c7a495401992450cc20264066878b0fa6472c4224015801a001c00a85d314c10056006801713f6001c01280a1041a29448f48357147609fc66a8a0a801b00941408007002a00342e98c3e802f022c003400d802a0144003808b19aa0d5c00a800d004a02841408ad71862147c01e4015802a001c280801706c6448c1548454802f140400382f909fe1c147ec4015800e00bc01880150086022c00b404385120092018d1ed002b001c01880150ba631da00ac031000e00540458ae4802b001c012911f0062010c4af883910e21c0441b825f03221dbc05091e91b4a335463680af06821bec00a93c70e42461485e86b10d5e32b2021c02505122d72018c0070062010c2e9802505122dba021c0070062022c012804305122aaa021c031000e47a4012825f001a028401e828916bd00f688f883910e21c0441b87ed03221dbc9e38721022e4614922808d019a4b2c3cb87c8802b1fb43b793c70df64914390925506960052018c00723d2009488f883910e21c0441b825f0322022c2e98317235a335418a80af210a0d0435a80310fda0034012876f014232bc4b48aed18fa4f1c37d92450e42495400ad1850d4644f432e806e801b00f400c8095007a288c00a800d08ea009466a834106ce0c5c1ac8be3050e48545eb403d807a005423a8025011627ec56b819123d22b9c6d285d3015e2bdc5e586fb24260d041ba82ff061a31ca01ec015012a00f4511808b13f500f61408024802b00540a24017802e042200ac015005f174c003401588ea050c29b84cf0d961464012806d007a00bc3038014805f077c017403d804a00f40d78b6e807b1b2c23a86a508a100be050809517c62dbc64f8a61012633541a083571dea3212012c0a1012a029c0128065005e016402a809106ae0d8c04b8063013500be04a80a7004a019466a805900aa024402891e9012e018c045809a804b02542e980a68017002c0124021808e096a00ac6a50ce641ba005c08f0c1200bc021825b007a0054005836500ce36940104043807a0054126800b00ce174c9c98021845e008201ec12100ce00540218231276a0424005802180ee1e9a00ac0150042017403f4021802a093401e805d06ea008415e86c480430054126802106ea127c14680e10b3600bc12680a300ce43bc103800900a236941e2821304ca106400985d30212002c04082b10f3500862568755002a008410c82a0802b02c400a875500c20d5c7784061802a1d54017803d00ce017402080610bfe1e1425f8050802b01ac00a806880d701ac044c06700a101ae01e806b03ea06cc33c406b80ba03ec02084bf066a01ac3ad86e080d3019c940805100ba09c4164875b2319005601e81fd00a202d4090811f00ba127c97d855d005e0424005915d00d20054232809d00da157c15a86cd011102d60fe8da5021201dc0b640b1805e096a056c24b1cf101ae0288015042a225a008c01100d5008e00880228157004407840a9802203ba005c0110015029e00880be814b004413d40a18022075a04fc01107a5026e0088af2812f004464040918022297203ac011149501c60088c4a80cb004465e405b80222b7a02cc01112e901560088978809f0974003404784ae00be0178051049e094c9bc855d0ac2035404f837b02121d449a1404594c227ec8c28a50804f00b429d82b306a6144c7cd400f80fa003c013811d1f923b140f68fcb0c86009c3288023040a013400e8047075a04cc7018045003a01d47e58ec503da0eb40998e03032a190c036807107d608ec9b7839f25661adc389849900d5011e02380279d8a02547e481ed1f96190c01380050e7a013c004820500ca0bcc02c8fbf07ee016c6f980710466028402a405b8bda07b404a81790dbd009e8718fc9075a0efc7de8fc50b2a4a4c12a884f10b221544298e610efe1ed4432885d0d7e183c7018001073a12942538fc3019e4a347e38fcd09061c542ac8294801f003c7e580271ea200941d6809103ea080478d8fc90b2e016a048c025001243bc1e24027803a009c904806c804f093c0138074801f003c3498155004a3f2c1e18fc9077e3ef42ca83ad1ea2024478d805b8372016a048c04d03ea4a048da8896801f00947e58fc5077e3ef41e18fc900ce01440368df307e202447e6800f1f861adc27382a281230094047c06724b102262c684e880f310bc0c3407783be066202dc5b1052500a612c80890051001e0e88019062e004400340578b6e015a015c4d300ad001e02d8007145a006404a8077011e00ac25583b1039e044407b93a880ef025405f80071c0a023c223405b800e006404a8067000a004405f8da50586134c2424007803202548e880bf235a36943a7805b000e0b0c8aa8067000a134c7e280790e45016e02d8019145a061403b405b8032474404a93a90076019c0fd805b014e10ac222801c80f302540e4830305022efa03bc1fb04e500be03380248057)) (q (ReplayFast.packedGroup 5 0x47f482c51cf10006004801f075a00340018015001e00b473d80ab03460064321802300be038c06d81f7004e01f434c80951cea38f4739878f109e2164429877f212a1ed442e8469035639b400083bf0396007416a923f24da39bc10b814d0e4a0584008402d834601f434c8003012a003400c82c508461eb43c08feb0c86008c3c781f71e3d0026013802f0062001403e802d062a0022018c00500fa00e4001800d058a0c540a0402f801a000c00a8e61058a3ee200fc01f00570554013c0030346013a00fc00300560032001c01f0242007c0aa8003001a003c153833900fa010200fc031010a009c0d18031075a000c03e8699012a006415581ab0f5a1e040d18699001a006432687db0c86008c3c781f70c9d000e0018121003d000e00180850061000e01380950032068c1558003005e01f434c81ab0f561eb43e0877f212a1e046d2815300ce008c0df8033075a121431d80bb0c860efc7989007278a11a47b0847b205500ce1d6903f206a3ccc3c7863b077e4024234813f03ba40b2017c07d006e00f40544003804e0eb404a800d0032003c15f80b31cf63754001866d0b0e00d43d68781005e324473c803324d100be1d686cb00fa49a473c4027805e020c0028007008a048400681a3004e00240fb864f008609442bc801704c2391c1598f4a808700bc0d18121000a020c0068045000e0964021806c808b00bc0d180070106011404285fb0e9649b418886aa808b00bc0038121010a00f60d185fb21ae127c4428011006f003405686431cf60b2c821402f803e00c46d28037007a17dc0aa802f0083003400c800f054e3e747cb8dfd1f361b4c321826a806f04b40064031803e0034105800e803f068c01b811b0062007c003403181ae00ec025804100a601340184037806e0034059800e8087068c0138183067219341f483ef056639bc93a801c807b027c052402583460092019ce790da639d2017c2bb07d900ae0d182c6802b0ae400a401f82d601ca00cc1ed00fa004c6d281df0346006402881eb003e003a012c025058a0e5a012c0871cc9007e090830d0ba647a4006801f1a06120471a40179b4a00ac012801718d5009600b802b005e022c5718051032e313c09380250eda0c541ba834121aa3162017c02b002e02545e9402b8eea46b40284025802e0144527809514420d944044017802e009404a8a20804b005c5218017149a003403a842f0c0e48cc04589f8802f005c012808b012a2f42012c017004a022c054402580a200ac41d887900ae0092015c43703220524036402580a200ac00b800d0d061b6c17f8659000d005e0c8802515c2016c21b808915b2) (ReplayFast.packedGroup 3 0x1c005807d0012000c00080048007002415d40018002000a004c07d001203e46d28017001e003400493b500ce01741ba837d06ae1d3c008801322aa008c0b681bd0daa1cac18184370f3a2dc2008c37d0ea2046c00880150035005e09080098012003403381028013002c004808b105d002612c825d06e60d5c3b0800d061a0c5418c805d0052056424081db002605b41d580090349005607b80168023097c0244001800218ba004c0010231000e77280018056000c0068025003e000403d803b0096125c97e924901ae000c013803f02d603e40108ffb00a50006006800300fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27656 : (runProg 6 (evenMask 217) (s27656,get4 s27656 0) p27656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h48 h68 h72 h76 h88 h90 h96 h98 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R (R Z7734 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R u68 Z1012 68),(R Z4762 u72 72),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2002 u47 47),Z5375,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2755,(R Z6969 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1192 24),(R (R Z4868 u72 72) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2146,(R Z5529 u90 90),Z2146,Z2146⟩,⟨Z2977,Z7157,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z500 76),(R Z4198 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1396,(R Z5129 u102 102),Z1396,Z1396⟩,⟨Z2348,Z5777,Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z7286 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4424,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5251,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z6212,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z7577,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3706,(R (R Z7751 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z1071,(R Z4784 u72 72),Z1071,Z1071⟩,⟨Z2036,Z5402,Z2036,Z2036⟩,⟨(R u63 Z2824 63),(R Z7034 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z281,(R Z3982 u72 72),Z281,Z281⟩,⟨(R Z1286 u90 90),(R Z4901 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2187 u98 98),(R Z5560 u90 90),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3012,Z7190,Z3012,Z3012⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4252,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1468,Z5175,Z1468,Z1468⟩,⟨Z2365,(R Z5809 u102 102),Z2365,Z2365⟩,⟨Z3201,(R Z7351 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4508,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,(R Z5284 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2622 113),(R (R Z6496 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z7601,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R (R Z7767 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R u24 Z1089 24),(R Z4803 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5436,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2871,(R Z7066 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z346 79),(R Z4018 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,Z5073,Z1303,Z1303⟩,⟨Z2241,Z5588,Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z7226,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,Z4308,Z669,Z669⟩,⟨Z1500,Z5205,Z1500,Z1500⟩,⟨(R u48 Z2466 48),Z5872,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u63 Z3233 63),(R Z7393 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z922,Z4624,Z922,Z922⟩,⟨(R u68 Z1854 68),Z5315,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z6628,Z2669,Z2669⟩,⟨Z3517,(R (R Z7645 u34 34) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3816,(R Z7843 u108 108),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1130 24),(R (R Z4825 u72 72) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2113,Z5496,Z2113,Z2113⟩,⟨(R u49 Z2927 49),(R (R Z7108 u34 34) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,Z5100,Z1366,Z1366⟩,⟨(R Z2318 u47 47),(R Z5674 u102 102),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3099,(R (R Z7250 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z714,(R Z4372 u90 90),Z714,Z714⟩,⟨Z1536,(R Z5225 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2527 113),Z6128,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7450 u34 34) u98 98),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u24 Z971 24),Z4700,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1927,(R Z5338 u90 90),Z1927,Z1927⟩,⟨Z2695,Z6906,Z2695,Z2695⟩,⟨Z3572,(R Z7687 u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3656,(R (R (R Z7739 u34 34) u98 98) u118 118),(R u1 Z7 1)⟩,⟨Z1025,(R Z4769 u72 72),Z1025,Z1025⟩,⟨Z2009,Z5380,Z2009,Z2009⟩,⟨Z2768,(R Z6990 u118 118),Z2768,Z2768⟩⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨(R u24 Z1201 24),(R (R Z4874 u72 72) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2155,(R Z5543 u90 90),Z2155,Z2155⟩,⟨Z2982,Z7171,Z2982,Z2982⟩⟩,⟨⟨(R u15 Z531 15),Z4206,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1418 u12 12),Z5154,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u48 Z2352 48),Z5788,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3162 127),(R Z7290 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4458,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5257,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6292,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R (R Z7755 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z1076,(R Z4789 u72 72),Z1076,Z1076⟩,⟨Z2040,Z5410,Z2040,Z2040⟩,⟨(R u127 Z2840 127),Z7040,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z3993 u72 72) u90 90),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1291,Z5058,Z1291,Z1291⟩,⟨Z2193,(R Z5566 u90 90),Z2193,Z2193⟩,⟨(R Z3016 u90 90),(R Z7197 u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4256,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,Z5190,Z1478,Z1478⟩,⟨Z2381,(R Z5816 u102 102),Z2381,Z2381⟩,⟨Z3213,(R (R Z7355 u34 34) u98 98),Z3213,Z3213⟩⟩,⟨⟨Z886,Z4577,Z886,Z886⟩,⟨Z1815,Z5296,Z1815,Z1815⟩,⟨(R u113 Z2633 113),(R (R Z6540 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7622,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3769,(R Z7808 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1094,(R Z4807 u72 72),Z1094,Z1094⟩,⟨Z2083,Z5447,Z2083,Z2083⟩,⟨Z2880,(R Z7080 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R Z375 u4 4),(R Z4032 u72 72),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1307,(R Z5079 u102 102),Z1307,Z1307⟩,⟨(R u48 Z2248 48),Z5614,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3068,(R Z7233 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z692,Z4318,Z692,Z692⟩,⟨Z1508,Z5209,Z1508,Z1508⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6044,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u63 Z3241 63),Z7411,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z940,Z4644,Z940,Z940⟩,⟨Z1879,Z5320,Z1879,Z1879⟩,⟨Z2673,(R Z6668 u118 118),Z2673,Z2673⟩,⟨Z3524,(R (R Z7649 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3830,(R Z7847 u108 108),(R (R u68 Z190 68) u72 72)⟩,⟨Z1171,(R Z4835 u72 72),Z1171,Z1171⟩,⟨Z2122,Z5507,Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R Z7123 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z465,Z4168,Z465,Z465⟩,⟨Z1375,(R Z5105 u90 90),Z1375,Z1375⟩,⟨Z2327,Z5690,Z2327,Z2327⟩,⟨Z3115,(R (R (R Z7255 u34 34) u98 98) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z718 u80 80),(R Z4395 u90 90),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1546,(R Z5230 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2531 113),Z6148,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7472 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u24 Z977 24),Z4722,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1934,(R Z5343 u102 102),Z1934,Z1934⟩,⟨Z2699,Z6914,Z2699,Z2699⟩,⟨Z3579,(R (R Z7694 u34 34) u98 98),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R (R (R Z7743 u34 34) u98 98) u108 108),(R u1 Z18 1)⟩,⟨Z1048,(R Z4774 u72 72),Z1048,Z1048⟩,⟨Z2024,(R Z5385 u102 102),Z2024,Z2024⟩,⟨Z2775,(R (R Z6995 u34 34) u98 98),Z2775,Z2775⟩⟩,⟨⟨Z261,Z3881,Z261,Z261⟩,⟨Z1236,(R Z4881 u72 72),Z1236,Z1236⟩,⟨Z2168,(R Z5549 u90 90),Z2168,Z2168⟩,⟨Z2989,Z7177,Z2989,Z2989⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4228,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5158 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2356,(R Z5794 u102 102),Z2356,Z2356⟩,⟨Z3177,(R (R Z7322 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4468,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1774,Z5274,Z1774,Z1774⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6412 u34 34) u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3412,(R (R Z7589 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R (R Z7759 u34 34) u98 98) u108 108),Z35⟩,⟨(R u24 Z1080 24),(R Z4793 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u48 Z2045 48),(R Z5419 u90 90),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z2849 127),Z7044,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,(R Z3998 u72 72),Z300,Z300⟩,⟨Z1295,Z5063,Z1295,Z1295⟩,⟨Z2204,(R Z5574 u90 90),Z2204,Z2204⟩,⟨(R u63 Z3023 63),Z7216,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4280 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z5195,Z1482,Z1482⟩,⟨(R (R Z2396 u102 102) u112 112),Z5840,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3222,(R (R Z7359 u34 34) u98 98),Z3222,Z3222⟩⟩,⟨⟨Z902,(R Z4592 u102 102),Z902,Z902⟩,⟨Z1824,Z5302,Z1824,Z1824⟩,⟨Z2647,(R (R (R Z6552 u34 34) u98 98) u108 108),Z2647,Z2647⟩,⟨Z3493,Z7629,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R Z7824 u108 108),(R u65 Z126 65)⟩,⟨Z1110,(R (R Z4814 u72 72) u90 90),Z1110,Z1110⟩,⟨Z2089,Z5470,Z2089,Z2089⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7097 u34 34) u98 98),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4044 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1313,Z5085,Z1313,Z1313⟩,⟨Z2256,(R Z5624 u102 102),Z2256,Z2256⟩,⟨Z3087,Z7237,Z3087,Z3087⟩⟩,⟨⟨Z696,Z4346,Z696,Z696⟩,⟨Z1519,Z5214,Z1519,Z1519⟩,⟨(R u49 Z2509 49),(R (R Z6064 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R (R Z7424 u34 34) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z950,Z4661,Z950,Z950⟩,⟨Z1896,Z5325,Z1896,Z1896⟩,⟨Z2683,(R Z6688 u108 108),Z2683,Z2683⟩,⟨Z3551,Z7669,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3847,(R Z7852 u118 118),(R u1 Z213 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4843 u72 72),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2134,(R (R Z5512 u90 90) u102 102),Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R (R Z7130 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4184,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1383,(R Z5110 u90 90),Z1383,Z1383⟩,⟨Z2338,(R Z5758 u102 102),Z2338,Z2338⟩,⟨(R Z3122 u108 108),(R Z7273 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4400 u90 90),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5235,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6168,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z7486 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u24 Z988 24),Z4730,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1944,Z5350,Z1944,Z1944⟩,⟨(R u49 Z2717 49),(R (R Z6922 u34 34) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3593,(R Z7716 u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,(R (R Z7747 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z1057,(R Z4778 u72 72),Z1057,Z1057⟩,⟨Z2030,Z5394,Z2030,Z2030⟩,⟨(R u63 Z2808 63),(R (R (R Z6999 u34 34) u98 98) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1273,(R Z4888 u72 72),Z1273,Z1273⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z5554 u90 90) u102 102),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3002,Z7185,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),Z4244,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5163 u102 102),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u48 Z2361 48),(R Z5801 u102 102),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3197,Z7331,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4492,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1787,(R Z5278 u102 102),Z1787,Z1787⟩,⟨(R u49 Z2606 49),Z6452,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3420,(R (R Z7593 u34 34) u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3759,(R (R Z7763 u34 34) u98 98),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1085,(R Z4798 u72 72),Z1085,Z1085⟩,⟨Z2053,(R Z5425 u90 90),Z2053,Z2053⟩,⟨Z2859,Z7052,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),(R Z4010 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1299,Z5068,Z1299,Z1299⟩,⟨(R Z2236 u108 108),(R Z5580 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),Z7221,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4301,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1495 u95 95),Z5200,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5850,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u118 118),(R Z7381 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z913,(R Z4612 u102 102),Z913,Z913⟩,⟨(R Z1843 u4 4),Z5311,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2665,(R (R Z6568 u34 34) u98 98),Z2665,Z2665⟩,⟨Z3500,(R (R Z7633 u34 34) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,Z7831,(R u65 Z130 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4819 u72 72) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2107,(R Z5480 u102 102),Z2107,Z2107⟩,⟨Z2912,(R Z7102 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z5092,Z1350,Z1350⟩,⟨Z2300,Z5665,Z2300,Z2300⟩,⟨Z3094,(R Z7246 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z704,Z4362,Z704,Z704⟩,⟨(R u96 Z1529 96),Z5220,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2518 49),Z6100,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R Z7442 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z966,Z4672,Z966,Z966⟩,⟨(R Z1919 u102 102),(R Z5330 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2690,Z6901,Z2690,Z2690⟩,⟨Z3560,(R Z7679 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1185 24),(R Z4860 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2139,(R Z5522 u90 90),Z2139,Z2139⟩,⟨Z2961,(R (R Z7134 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z486 76),Z4191,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1390 u95 95),Z5117,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2343,Z5768,Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z7277,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4411 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5244,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2539 113),(R (R Z6196 u34 34) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7569,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z1005,(R Z4753 u72 72),Z1005,Z1005⟩,⟨Z1978,Z5360,Z1978,Z1978⟩,⟨(R u113 Z2743 113),Z6939,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7730 u118 118),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R (R Z7735 u34 34) u98 98),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R Z4765 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2004,Z5376,Z2004,Z2004⟩,⟨Z2761,(R (R Z6972 u34 34) u98 98),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1194 24),(R (R Z4869 u72 72) u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2148,(R Z5530 u90 90),Z2148,Z2148⟩,⟨Z2978,Z7159,Z2978,Z2978⟩⟩,⟨⟨(R Z510 u90 90),(R Z4199 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1398,Z5135,Z1398,Z1398⟩,⟨(R u48 Z2349 48),Z5781,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3152 127),Z7287,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4436 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5252,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6216 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R (R Z7578 u34 34) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R (R (R Z7752 u34 34) u98 98) u118 118),(R u65 Z27 65)⟩,⟨Z1072,(R (R Z4785 u72 72) u90 90),Z1072,Z1072⟩,⟨Z2037,Z5405,Z2037,Z2037⟩,⟨(R u63 Z2826 63),(R Z7036 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z290,(R Z3984 u72 72),Z290,Z290⟩,⟨Z1287,(R Z4902 u72 72),Z1287,Z1287⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5563 u90 90),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3013 u90 90),Z7191,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4253,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1469,Z5177,Z1469,Z1469⟩,⟨Z2367,(R Z5810 u102 102),Z2367,Z2367⟩,⟨Z3203,Z7352,Z3203,Z3203⟩⟩,⟨⟨Z864,Z4512,Z864,Z864⟩,⟨Z1812,Z5289,Z1812,Z1812⟩,⟨(R u113 Z2623 113),(R Z6516 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z7604,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R (R Z7768 u34 34) u98 98) u118 118),(R u65 Z69 65)⟩,⟨(R u24 Z1090 24),(R (R Z4804 u72 72) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z5440,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u24 Z2872 24),Z7067,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4020 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1304,(R Z5074 u90 90),Z1304,Z1304⟩,⟨(R u48 Z2243 48),(R Z5589 u102 102),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3061 127),Z7227,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,Z4312,Z671,Z671⟩,⟨Z1505,Z5206,Z1505,Z1505⟩,⟨(R u48 Z2467 48),(R (R Z5914 u34 34) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u63 Z3237 63),(R Z7395 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z925,Z4628,Z925,Z925⟩,⟨(R u68 Z1863 68),Z5317,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2670,Z6632,Z2670,Z2670⟩,⟨Z3519,(R (R Z7646 u34 34) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3817,(R (R Z7844 u108 108) u118 118),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u24 Z1133 24),(R Z4828 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2115,Z5500,Z2115,Z2115⟩,⟨(R u49 Z2929 49),Z7111,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4156 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨(R Z2319 u47 47),(R Z5675 u102 102),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3106,(R (R Z7251 u34 34) u98 98),Z3106,Z3106⟩⟩,⟨⟨Z715,(R Z4376 u90 90),Z715,Z715⟩,⟨(R u96 Z1540 96),(R (R Z5226 u90 90) u102 102),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2528 113),(R (R Z6132 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R (R (R Z7451 u34 34) u98 98) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z972,Z4704,Z972,Z972⟩,⟨Z1928,(R Z5339 u90 90),Z1928,Z1928⟩,⟨Z2696,(R (R Z6907 u34 34) u98 98),Z2696,Z2696⟩,⟨Z3574,(R (R Z7688 u34 34) u98 98),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R (R Z7740 u34 34) u98 98),(R u1 Z8 1)⟩,⟨Z1031,(R (R Z4770 u72 72) u90 90),Z1031,Z1031⟩,⟨Z2010,Z5381,Z2010,Z2010⟩,⟨Z2770,(R (R Z6992 u34 34) u98 98),Z2770,Z2770⟩⟩,⟨⟨Z251,Z3878,Z251,Z251⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R Z4875 u72 72) u102 102),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R Z2158 u34 34),(R Z5544 u90 90),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2984,(R Z7172 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4208,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u96 Z1425 96),Z5155,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2353,(R Z5790 u102 102),Z2353,Z2353⟩,⟨(R u127 Z3164 127),Z7291,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4460,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5268 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6300,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7585,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R (R Z7756 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R u24 Z1077 24),(R (R Z4790 u72 72) u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u48 Z2041 48),Z5415,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z2841 127),Z7041,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z3994 u72 72) u90 90),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1292,(R Z5059 u90 90),Z1292,Z1292⟩,⟨Z2197,(R Z5569 u90 90),Z2197,Z2197⟩,⟨(R Z3017 u90 90),(R Z7200 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4260 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1479,Z5191,Z1479,Z1479⟩,⟨Z2384,Z5817,Z2384,Z2384⟩,⟨Z3215,(R (R Z7356 u34 34) u98 98),Z3215,Z3215⟩⟩,⟨⟨Z887,Z4579,Z887,Z887⟩,⟨Z1817,Z5297,Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R (R Z6541 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R Z7624 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3773,(R Z7809 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1095,(R Z4810 u72 72),Z1095,Z1095⟩,⟨Z2084,Z5451,Z2084,Z2084⟩,⟨Z2891,Z7081,Z2891,Z2891⟩⟩,⟨⟨Z406,(R Z4038 u72 72),Z406,Z406⟩,⟨Z1308,Z5081,Z1308,Z1308⟩,⟨Z2250,Z5616,Z2250,Z2250⟩,⟨Z3071,Z7234,Z3071,Z3071⟩⟩,⟨⟨Z693,Z4322,Z693,Z693⟩,⟨Z1510,Z5210,Z1510,Z1510⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6052,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7413 u34 34) u98 98),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z941,Z4648,Z941,Z941⟩,⟨Z1885,Z5321,Z1885,Z1885⟩,⟨Z2678,Z6672,Z2678,Z2678⟩,⟨Z3525,(R (R (R Z7650 u34 34) u98 98) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z194,Z3842,(R (R Z7848 u108 108) u118 118),Z194⟩,⟨Z1174,(R Z4839 u72 72),Z1174,Z1174⟩,⟨Z2130,Z5508,Z2130,Z2130⟩,⟨(R u113 Z2946 113),Z7127,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z476,Z4172,Z476,Z476⟩,⟨Z1376,(R (R Z5106 u90 90) u102 102),Z1376,Z1376⟩,⟨Z2328,Z5700,Z2328,Z2328⟩,⟨(R Z3118 u108 108),(R (R Z7256 u34 34) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4396 u90 90),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1551 u90 90),(R Z5232 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2532 113),(R Z6152 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z7473,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u24 Z981 24),Z4724,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1938,Z5344,Z1938,Z1938⟩,⟨(R u49 Z2705 49),(R Z6915 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3585,(R (R (R Z7695 u34 34) u98 98) u118 118),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R (R Z7744 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z1051,(R (R Z4775 u72 72) u102 102),Z1051,Z1051⟩,⟨Z2025,(R Z5387 u102 102),Z2025,Z2025⟩,⟨Z2776,(R (R (R Z6996 u34 34) u98 98) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z262,Z3882,Z262,Z262⟩,⟨Z1248,(R Z4883 u72 72),Z1248,Z1248⟩,⟨Z2169,(R Z5550 u90 90),Z2169,Z2169⟩,⟨Z2990,(R (R Z7178 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z550 79),Z4232,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),(R Z5159 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2358,(R Z5795 u102 102),Z2358,Z2358⟩,⟨Z3182,Z7324,Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4480 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1782,Z5275,Z1782,Z1782⟩,⟨Z2594,Z6428,Z2594,Z2594⟩,⟨Z3415,(R (R Z7590 u34 34) u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R (R Z7760 u34 34) u98 98) u108 108),(R u1 Z40 1)⟩,⟨Z1081,(R Z4794 u72 72),Z1081,Z1081⟩,⟨(R u48 Z2047 48),(R Z5421 u90 90),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 Z2850 127),Z7046,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4000 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1296,(R Z5064 u102 102),Z1296,Z1296⟩,⟨(R Z2212 u47 47),(R Z5575 u90 90),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3024 63),(R (R Z7217 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4284,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5196,Z1490,Z1490⟩,⟨(R Z2397 u112 112),Z5841,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R Z3224 u118 118),(R (R (R Z7360 u34 34) u98 98) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z903,(R Z4596 u102 102),Z903,Z903⟩,⟨Z1826,Z5304,Z1826,Z1826⟩,⟨Z2652,(R (R Z6556 u34 34) u98 98),Z2652,Z2652⟩,⟨Z3495,(R Z7630 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R (R Z7825 u108 108) u118 118),(R u65 Z127 65)⟩,⟨Z1119,(R (R Z4816 u72 72) u90 90),Z1119,Z1119⟩,⟨Z2095,Z5472,Z2095,Z2095⟩,⟨(R (R Z2909 u88 88) u118 118),Z7098,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4046 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1314,Z5086,Z1314,Z1314⟩,⟨(R u48 Z2259 48),Z5645,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3091,(R (R Z7238 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨Z697,Z4350,Z697,Z697⟩,⟨Z1520,Z5215,Z1520,Z1520⟩,⟨(R u49 Z2510 49),(R Z6084 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z7432 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z960,Z4663,Z960,Z960⟩,⟨Z1911,Z5326,Z1911,Z1911⟩,⟨Z2684,Z6884,Z2684,Z2684⟩,⟨Z3553,Z7670,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4846 u72 72),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2135,(R Z5515 u90 90),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4188,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1387,(R Z5112 u90 90),Z1387,Z1387⟩,⟨Z2339,(R Z5760 u102 102),Z2339,Z2339⟩,⟨(R Z3123 u108 108),Z7274,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4404 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 Z1645 96),Z5237,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2536 113),Z6172,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R Z7488 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z998,Z4732,Z998,Z998⟩,⟨(R Z1945 u34 34),Z5351,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2719 49),(R Z6930 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,Z7717,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3699,(R (R Z7748 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z1058,(R Z4781 u72 72),Z1058,Z1058⟩,⟨(R u48 Z2032 48),Z5395,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u63 Z2811 63),(R (R Z7000 u34 34) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z271,Z3915,Z271,Z271⟩,⟨(R Z1282 u90 90),(R Z4889 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z5556 u90 90) u102 102),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3003,(R Z7186 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4246,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u76 Z1440 76),(R Z5164 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u48 Z2362 48),(R Z5802 u102 102),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3198,(R (R Z7333 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4496,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1788,(R Z5280 u102 102),Z1788,Z1788⟩,⟨(R u49 Z2608 49),(R (R Z6456 u34 34) u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3451,(R (R Z7594 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3760,(R (R (R Z7764 u34 34) u98 98) u118 118),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1086,(R (R Z4799 u72 72) u90 90),Z1086,Z1086⟩,⟨Z2062,(R Z5428 u90 90),Z2062,Z2062⟩,⟨Z2860,Z7055,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z341 79),(R Z4012 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,Z5070,Z1300,Z1300⟩,⟨(R Z2237 u108 108),(R Z5584 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),Z7223,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4302,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1496 u95 95),Z5201,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5851,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u118 118),Z7382,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4616 u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1844 u4 4) u34 34),Z5312,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨Z2666,Z6600,Z2666,Z2666⟩,⟨Z3503,Z7642,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3810,(R Z7833 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4820 u72 72) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2108,Z5491,Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z7104,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,(R Z5093 u102 102),Z1362,Z1362⟩,⟨Z2301,Z5669,Z2301,Z2301⟩,⟨Z3095,Z7247,Z3095,Z3095⟩⟩,⟨⟨Z705,Z4364,Z705,Z705⟩,⟨(R u96 Z1530 96),Z5221,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2524 49),Z6104,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R (R Z7445 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z967,Z4676,Z967,Z967⟩,⟨(R Z1920 u102 102),(R (R Z5331 u90 90) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2692,Z6902,Z2692,Z2692⟩,⟨Z3563,(R Z7683 u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1186 24),(R Z4865 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2140,(R (R Z5523 u90 90) u102 102),Z2140,Z2140⟩,⟨Z2965,(R (R (R Z7135 u34 34) u98 98) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z489 76),Z4192,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1392 u95 95),(R Z5118 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2344,Z5771,Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R Z7281 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4412 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5246,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2540 113),Z6200,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7571,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4754 u72 72) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1989,Z5361,Z1989,Z1989⟩,⟨(R u113 Z2744 113),(R Z6944 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,Z7731,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R (R (R Z7736 u34 34) u98 98) u108 108),(R u1 Z5 1)⟩,⟨(R Z1018 u88 88),(R Z4766 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2006,Z5377,Z2006,Z2006⟩,⟨Z2764,(R Z6980 u118 118),Z2764,Z2764⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R u24 Z1195 24),(R (R Z4870 u72 72) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2149,(R Z5531 u90 90),Z2149,Z2149⟩,⟨Z2980,(R Z7166 u108 108),Z2980,Z2980⟩⟩,⟨⟨Z512,(R Z4200 u90 90),Z512,Z512⟩,⟨Z1403,Z5136,Z1403,Z1403⟩,⟨(R u48 Z2350 48),Z5786,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3153 127),(R Z7288 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4444,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5255,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6232,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,Z7581,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R (R Z7753 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z1074,(R Z4786 u72 72),Z1074,Z1074⟩,⟨(R u48 Z2038 48),Z5406,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z2834 127),Z7037,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3986 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1289,(R Z4903 u72 72),Z1289,Z1289⟩,⟨Z2189,(R Z5564 u90 90),Z2189,Z2189⟩,⟨(R Z3014 u90 90),(R (R Z7192 u34 34) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z618,Z4254,Z618,Z618⟩,⟨Z1470,Z5178,Z1470,Z1470⟩,⟨Z2368,(R Z5814 u102 102),Z2368,Z2368⟩,⟨Z3209,(R (R Z7353 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨Z875,Z4564,Z875,Z875⟩,⟨Z1813,Z5292,Z1813,Z1813⟩,⟨(R u113 Z2624 113),Z6532,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z7608,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7799,Z88⟩,⟨(R u24 Z1091 24),(R Z4805 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2081 u72 72) u112 112),Z5444,(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u24 Z2875 24),Z7069,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4024 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1305,Z5075,Z1305,Z1305⟩,⟨Z2245,Z5596,Z2245,Z2245⟩,⟨(R u127 Z3062 127),(R (R Z7228 u34 34) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,(R Z4314 u90 90),Z688,Z688⟩,⟨Z1506,Z5207,Z1506,Z1506⟩,⟨(R u48 Z2471 48),Z6032,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u63 Z3238 63),Z7396,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z926,Z4638,Z926,Z926⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5318 u102 102),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2671,(R Z6648 u118 118),Z2671,Z2671⟩,⟨Z3521,(R (R (R Z7647 u34 34) u98 98) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3823,(R Z7845 u108 108),(R u68 Z183 68)⟩,⟨Z1167,(R (R Z4829 u72 72) u102 102),Z1167,Z1167⟩,⟨Z2116,Z5501,Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R (R Z7118 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,⟨Z1370,(R Z5102 u90 90),Z1370,Z1370⟩,⟨(R Z2321 u47 47),(R Z5677 u102 102),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3108,(R (R (R Z7252 u34 34) u98 98) u108 108),Z3108,Z3108⟩⟩,⟨⟨Z716,(R (R Z4388 u90 90) u102 102),Z716,Z716⟩,⟨(R u96 Z1541 96),(R Z5228 u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2529 113),Z6136,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R (R Z7452 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z974,Z4708,Z974,Z974⟩,⟨Z1932,Z5340,Z1932,Z1932⟩,⟨Z2697,Z6910,Z2697,Z2697⟩,⟨Z3575,(R (R Z7690 u34 34) u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R (R Z7741 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z1032,(R Z4771 u72 72),Z1032,Z1032⟩,⟨Z2015,(R Z5382 u102 102),Z2015,Z2015⟩,⟨Z2773,(R (R Z6993 u34 34) u98 98),Z2773,Z2773⟩⟩,⟨⟨Z258,Z3879,Z258,Z258⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z4877 u72 72),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2159,(R Z5545 u90 90),Z2159,Z2159⟩,⟨Z2986,Z7175,Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4220 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5156,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2354,(R Z5791 u102 102),Z2354,Z2354⟩,⟨(R u127 Z3166 127),(R Z7292 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4462,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z5270,Z1765,Z1765⟩,⟨(R u113 Z2571 113),(R (R Z6312 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,Z7587,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R (R (R Z7757 u34 34) u98 98) u118 118),(R u65 Z32 65)⟩,⟨(R u24 Z1078 24),(R Z4791 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2043,Z5416,Z2043,Z2043⟩,⟨(R u127 Z2846 127),Z7042,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z3995 u72 72) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1293,Z5060,Z1293,Z1293⟩,⟨Z2198,(R Z5570 u90 90),Z2198,Z2198⟩,⟨Z3018,Z7201,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),Z4264,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,Z5193,Z1480,Z1480⟩,⟨Z2393,Z5825,Z2393,Z2393⟩,⟨Z3216,(R (R (R Z7357 u34 34) u98 98) u108 108),Z3216,Z3216⟩⟩,⟨⟨Z888,Z4584,Z888,Z888⟩,⟨Z1818,Z5300,Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R (R Z6544 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,(R Z7626 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3774,(R Z7813 u118 118),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R Z4811 u72 72),Z1107,Z1107⟩,⟨Z2086,Z5452,Z2086,Z2086⟩,⟨Z2902,Z7095,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z414 1),(R Z4040 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1310,Z5082,Z1310,Z1310⟩,⟨(R u48 Z2253 48),(R Z5617 u102 102),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3085,Z7235,Z3085,Z3085⟩⟩,⟨⟨Z694,(R Z4334 u102 102),Z694,Z694⟩,⟨Z1517,Z5212,Z1517,Z1517⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6056,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3248 127),(R Z7421 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z948,Z4652,Z948,Z948⟩,⟨Z1886,Z5322,Z1886,Z1886⟩,⟨Z2679,(R Z6677 u108 108),Z2679,Z2679⟩,⟨Z3546,(R (R Z7651 u34 34) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3843,Z7850,(R u1 Z200 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4840 u72 72) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2131,(R Z5509 u90 90),Z2131,Z2131⟩,⟨(R u113 Z2947 113),(R (R Z7128 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z478,Z4178,Z478,Z478⟩,⟨Z1381,(R Z5108 u90 90),Z1381,Z1381⟩,⟨Z2329,Z5705,Z2329,Z2329⟩,⟨(R Z3120 u108 108),(R Z7263 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4397 u90 90),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5233 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6156,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7479 u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u24 Z983 24),Z4726,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1939,Z5347,Z1939,Z1939⟩,⟨(R u49 Z2706 49),Z6916,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R (R Z7696 u34 34) u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R (R Z7745 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z1052,(R Z4776 u72 72),Z1052,Z1052⟩,⟨Z2028,(R Z5388 u102 102),Z2028,Z2028⟩,⟨Z2778,(R (R Z6997 u34 34) u98 98),Z2778,Z2778⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨Z1259,(R Z4886 u72 72),Z1259,Z1259⟩,⟨Z2172,(R (R Z5552 u90 90) u102 102),Z2172,Z2172⟩,⟨Z2991,Z7181,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z551 79),Z4236,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u76 Z1437 76) 96),(R Z5160 u102 102),(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨(R u48 Z2359 48),(R Z5797 u102 102),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3194,Z7329,Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4484,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1784,Z5276,Z1784,Z1784⟩,⟨(R u49 Z2597 49),(R Z6432 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R (R Z7591 u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R (R (R (R Z7761 u34 34) u98 98) u108 108) u118 118),(R u1 Z41 1)⟩,⟨Z1082,(R Z4796 u72 72),Z1082,Z1082⟩,⟨(R u48 Z2048 48),(R (R Z5422 u90 90) u102 102),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z2852 127),Z7050,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4002 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1297,Z5066,Z1297,Z1297⟩,⟨(R Z2214 u47 47),(R Z5576 u90 90),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3025 63),Z7218,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4288,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,Z5198,Z1492,Z1492⟩,⟨(R (R Z2398 u102 102) u112 112),Z5845,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3225 u118 118),(R (R Z7361 u34 34) u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4600 u102 102),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1835,Z5306,Z1835,Z1835⟩,⟨Z2658,(R (R Z6560 u34 34) u98 98),Z2658,Z2658⟩,⟨Z3496,Z7631,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R Z7826 u108 108),(R u65 Z128 65)⟩,⟨(R Z1123 u88 88),(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2104,(R Z5478 u102 102),Z2104,Z2104⟩,⟨(R Z2910 u88 88),Z7100,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4048 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5087,Z1341,Z1341⟩,⟨(R Z2266 u12 12),Z5650,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3092,Z7241,Z3092,Z3092⟩⟩,⟨⟨Z702,Z4358,Z702,Z702⟩,⟨(R Z1522 u32 32),Z5216,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2511 49),Z6088,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),Z7433,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z964,Z4664,Z964,Z964⟩,⟨Z1912,(R Z5327 u90 90),Z1912,Z1912⟩,⟨Z2685,(R (R Z6891 u34 34) u98 98),Z2685,Z2685⟩,⟨Z3557,(R Z7671 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1181 u95 95),(R Z4847 u72 72),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2136,(R Z5519 u90 90),Z2136,Z2136⟩,⟨(R u113 Z2956 113),(R (R (R Z7132 u34 34) u98 98) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4189,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1388 u95 95),(R Z5113 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2341,Z5766,Z2341,Z2341⟩,⟨Z3124,Z7275,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),(R Z4409 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R Z5238 u102 102),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2537 113),Z6184,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7567,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4751 u72 72),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1950 u34 34),Z5353,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2738 113),Z6933,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,(R Z7726 u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R (R (R Z7749 u34 34) u98 98) u108 108),(R u65 Z24 65)⟩,⟨Z1063,(R Z4782 u72 72),Z1063,Z1063⟩,⟨Z2034,Z5400,Z2034,Z2034⟩,⟨(R u63 Z2814 63),(R Z7020 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z272,(R Z3938 u102 102),Z272,Z272⟩,⟨(R Z1283 u90 90),(R Z4891 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2185 u108 108),(R (R Z5557 u90 90) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3005,Z7187,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z594 76),Z4248,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1447,Z5170,Z1447,Z1447⟩,⟨(R u48 Z2363 48),(R Z5806 u102 102),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3199,Z7340,Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4502,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,(R Z5282 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2610 49),Z6468,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R (R (R Z7595 u34 34) u98 98) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3761,(R (R Z7765 u34 34) u98 98),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1087 24),(R Z4800 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5429 u90 90),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u24 Z2863 24),(R (R Z7058 u34 34) u98 98),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4014 u72 72) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,Z5071,Z1301,Z1301⟩,⟨(R Z2238 u108 108),(R Z5585 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),Z7224,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4303,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1497 u95 95),Z5202,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5866,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u118 118),(R Z7389 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4617 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1850,(R Z5313 u90 90),Z1850,Z1850⟩,⟨Z2667,Z6604,Z2667,Z2667⟩,⟨Z3505,(R (R Z7643 u34 34) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3813,(R Z7834 u108 108),(R u76 (R u68 Z176 68) 76)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z4823 u72 72) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2110,Z5492,Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R Z7105 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1363,Z5095,Z1363,Z1363⟩,⟨Z2303,Z5670,Z2303,Z2303⟩,⟨Z3096,(R (R Z7248 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z706,Z4366,Z706,Z706⟩,⟨Z1534,(R Z5222 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2525 113),Z6108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R (R Z7446 u34 34) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z969,Z4688,Z969,Z969⟩,⟨(R Z1922 u102 102),(R Z5333 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2693,Z6904,Z2693,Z2693⟩,⟨Z3564,(R Z7685 u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1188 24),(R Z4866 u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2142,(R Z5525 u90 90),Z2142,Z2142⟩,⟨Z2969,(R (R Z7136 u34 34) u98 98),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z496 76),Z4194,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1393 u95 95),Z5124,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2345,Z5772,Z2345,Z2345⟩,⟨(R u63 Z3136 63),(R Z7284 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4414 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5248,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨Z2541,Z6204,Z2541,Z2541⟩,⟨Z3317,Z7572,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4758 u72 72),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1990,(R Z5373 u102 102),Z1990,Z1990⟩,⟨(R u113 Z2745 113),(R (R Z6961 u34 34) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7732 u118 118),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,(R (R Z7738 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z1023,(R Z4768 u72 72),Z1023,Z1023⟩,⟨Z2007,Z5379,Z2007,Z2007⟩,⟨Z2767,Z6981,Z2767,Z2767⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u24 Z1198 24),(R (R Z4873 u72 72) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2152,(R (R Z5542 u90 90) u102 102),Z2152,Z2152⟩,⟨Z2981,Z7169,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z524 15),Z4204,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1409,(R Z5148 u102 102),Z1409,Z1409⟩,⟨(R u48 Z2351 48),Z5787,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3154 127),Z7289,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4448,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5256,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R (R Z6256 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R Z7583 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R (R (R Z7754 u34 34) u98 98) u108 108),(R u65 Z29 65)⟩,⟨Z1075,(R Z4787 u72 72),Z1075,Z1075⟩,⟨(R u48 Z2039 48),Z5409,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z2837 127),Z7038,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z3988 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1290,Z5057,Z1290,Z1290⟩,⟨Z2191,(R Z5565 u90 90),Z2191,Z2191⟩,⟨(R Z3015 u90 90),Z7195,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4255,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z5186,Z1471,Z1471⟩,⟨Z2380,(R Z5815 u102 102),Z2380,Z2380⟩,⟨Z3210,(R (R Z7354 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z885,Z4568,Z885,Z885⟩,⟨Z1814,Z5295,Z1814,Z1814⟩,⟨(R u113 Z2632 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z7617,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R Z7801 u118 118),(R u1 Z104 1)⟩,⟨(R u24 Z1092 24),(R Z4806 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5445 u102 102),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u24 Z2878 24),(R (R Z7072 u34 34) u98 98),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4028 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1306,Z5076,Z1306,Z1306⟩,⟨(R u48 Z2247 48),Z5610,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3063 127),Z7231,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,(R Z4316 u90 90),Z689,Z689⟩,⟨Z1507,(R Z5208 u90 90),Z1507,Z1507⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6040,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u63 Z3240 63),(R Z7397 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z939,Z4640,Z939,Z939⟩,⟨Z1873,Z5319,Z1873,Z1873⟩,⟨Z2672,Z6652,Z2672,Z2672⟩,⟨Z3522,(R (R Z7648 u34 34) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3829,(R (R Z7846 u108 108) u118 118),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1168,(R Z4831 u72 72),Z1168,Z1168⟩,⟨Z2119,Z5506,Z2119,Z2119⟩,⟨(R u113 Z2940 113),Z7121,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,⟨Z1371,(R Z5103 u90 90),Z1371,Z1371⟩,⟨Z2326,(R Z5678 u102 102),Z2326,Z2326⟩,⟨Z3112,(R (R Z7254 u34 34) u98 98),Z3112,Z3112⟩⟩,⟨⟨Z717,(R Z4392 u90 90),Z717,Z717⟩,⟨(R u96 Z1542 96),(R Z5229 u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7471,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u24 Z975 24),Z4721,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1933,Z5342,Z1933,Z1933⟩,⟨Z2698,(R Z6912 u108 108),Z2698,Z2698⟩,⟨Z3578,(R (R (R Z7692 u34 34) u98 98) u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R (R Z7742 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z1046,(R Z4772 u72 72),Z1046,Z1046⟩,⟨Z2016,(R Z5383 u102 102),Z2016,Z2016⟩,⟨Z2774,(R (R Z6994 u34 34) u98 98),Z2774,Z2774⟩⟩,⟨⟨Z260,Z3880,Z260,Z260⟩,⟨Z1235,(R Z4880 u72 72),Z1235,Z1235⟩,⟨(R Z2162 u34 34),(R Z5548 u90 90),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2988,Z7176,Z2988,Z2988⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4224,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u96 Z1427 96),(R Z5157 u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2355,(R Z5793 u102 102),Z2355,Z2355⟩,⟨Z3175,(R (R Z7297 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4464,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1773,Z5271,Z1773,Z1773⟩,⟨(R u113 Z2576 113),(R Z6332 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3395,(R (R Z7588 u34 34) u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R (R Z7758 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R u24 Z1079 24),(R Z4792 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u48 Z2044 48),Z5417,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z2847 127),(R (R Z7043 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z3996 u72 72) u90 90),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1294,Z5061,Z1294,Z1294⟩,⟨Z2203,(R Z5571 u90 90),Z2203,Z2203⟩,⟨(R u63 Z3019 63),Z7215,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4268,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,(R Z5194 u90 90),Z1481,Z1481⟩,⟨(R (R Z2395 u102 102) u112 112),Z5835,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3219,(R (R Z7358 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨Z889,(R Z4590 u102 102),Z889,Z889⟩,⟨Z1823,Z5301,Z1823,Z1823⟩,⟨(R u113 Z2636 113),(R (R Z6548 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,Z7627,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3793,Z7816,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R Z4812 u72 72),Z1108,Z1108⟩,⟨Z2087,Z5453,Z2087,Z2087⟩,⟨(R (R Z2907 u88 88) u118 118),Z7096,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4042 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1311,Z5083,Z1311,Z1311⟩,⟨(R u48 Z2254 48),(R Z5622 u102 102),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3086,(R Z7236 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z695,Z4344,Z695,Z695⟩,⟨Z1518,(R Z5213 u102 102),Z1518,Z1518⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6060,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3249 127),Z7422,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z949,Z4656,Z949,Z949⟩,⟨Z1894,Z5324,Z1894,Z1894⟩,⟨Z2681,(R (R Z6684 u108 108) u118 118),Z2681,Z2681⟩,⟨Z3547,(R Z7668 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3845,(R Z7851 u118 118),(R u1 Z201 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4842 u72 72),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2133,(R Z5511 u90 90),Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R (R Z7129 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4180,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1382,(R Z5109 u90 90),Z1382,Z1382⟩,⟨Z2330,(R Z5753 u102 102),Z2330,Z2330⟩,⟨(R Z3121 u108 108),Z7264,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4399 u90 90),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5234 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6164 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7482 u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z985,Z4728,Z985,Z985⟩,⟨Z1940,Z5349,Z1940,Z1940⟩,⟨(R u49 Z2707 49),Z6919,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7715,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R (R (R Z7746 u34 34) u98 98) u118 118),(R u65 Z21 65)⟩,⟨Z1053,(R Z4777 u72 72),Z1053,Z1053⟩,⟨Z2029,(R Z5389 u102 102),Z2029,Z2029⟩,⟨Z2806,(R (R Z6998 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨Z1260,(R Z4887 u72 72),Z1260,Z1260⟩,⟨Z2181,(R (R Z5553 u90 90) u102 102),Z2181,Z2181⟩,⟨Z2992,(R Z7183 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),Z4242,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1438 96),(R Z5162 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u48 Z2360 48),(R Z5799 u102 102),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3195,(R Z7330 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4488,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1786,(R Z5277 u102 102),Z1786,Z1786⟩,⟨(R u49 Z2598 49),Z6448,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R (R (R Z7762 u34 34) u98 98) u108 108),(R u1 Z43 1)⟩,⟨Z1083,(R Z4797 u72 72),Z1083,Z1083⟩,⟨(R u48 Z2050 48),(R Z5424 u90 90),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2855,(R Z7051 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),(R Z4004 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1298,Z5067,Z1298,Z1298⟩,⟨Z2229,(R Z5578 u90 90),Z2229,Z2229⟩,⟨(R u63 Z3036 63),Z7220,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4292,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1494 u95 95),(R Z5199 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2400 u102 102) u112 112),Z5846,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3226,Z7380,Z3226,Z3226⟩⟩,⟨⟨(R Z912 u90 90),(R Z4604 u102 102),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R (R Z1840 u4 4) u34 34),Z5310,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨Z2664,(R (R (R Z6564 u34 34) u98 98) u118 118),Z2664,Z2664⟩,⟨Z3498,(R Z7632 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7830 u118 118),(R u65 Z129 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4818 u72 72) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2105,(R Z5479 u102 102),Z2105,Z2105⟩,⟨(R (R Z2911 u88 88) u118 118),Z7101,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5088 u90 90),Z1343,Z1343⟩,⟨Z2295,(R Z5663 u102 102),Z2295,Z2295⟩,⟨Z3093,Z7245,Z3093,Z3093⟩⟩,⟨⟨Z703,Z4360,Z703,Z703⟩,⟨(R u96 Z1528 96),Z5219,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u49 Z2514 49),(R Z6096 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R Z7434 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z965,Z4668,Z965,Z965⟩,⟨(R Z1918 u102 102),(R Z5328 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2687,(R Z6899 u118 118),Z2687,Z2687⟩,⟨Z3559,Z7672,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1183 24),(R (R Z4859 u72 72) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2137,(R Z5520 u90 90),Z2137,Z2137⟩,⟨(R u113 Z2958 113),(R (R Z7133 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4190,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1389 u95 95),(R Z5114 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2342,Z5767,Z2342,Z2342⟩,⟨(R u63 Z3126 63),(R Z7276 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4410 u90 90),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5241,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2538 113),Z6188,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R (R Z7568 u34 34) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4752 u72 72),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R Z5354 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2739 113),(R (R Z6936 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3598,(R Z7728 u118 118),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R (R Z7750 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z1070,(R Z4783 u72 72),Z1070,Z1070⟩,⟨(R u48 Z2035 48),Z5401,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u63 Z2823 63),(R (R Z7029 u108 108) u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z273,(R Z3980 u72 72),Z273,Z273⟩,⟨(R Z1285 u90 90),(R Z4893 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z5558 u90 90) u102 102),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3008,Z7189,Z3008,Z3008⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4250,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1452,Z5173,Z1452,Z1452⟩,⟨(R u48 Z2364 48),(R Z5808 u102 102),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3200,(R (R Z7343 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4504,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,(R Z5283 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2621 113),Z6492,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3454,(R (R Z7596 u34 34) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R (R (R Z7766 u34 34) u98 98) u118 118),(R u65 Z66 65)⟩,⟨(R u24 Z1088 24),(R Z4801 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z5430 u90 90),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u24 Z2866 24),Z7065,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4016 u72 72) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,Z5072,Z1302,Z1302⟩,⟨(R Z2240 u108 108),(R Z5586 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),(R Z7225 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4304,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1499 u95 95),Z5203,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 Z2465 48),Z5867,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 Z3232 63),(R Z7391 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z917,(R Z4620 u102 102),Z917,Z917⟩,⟨(R u68 Z1851 68),Z5314,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,(R Z6612 u108 108),Z2668,Z2668⟩,⟨Z3506,(R (R Z7644 u34 34) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3814,Z7841,(R u68 Z177 68)⟩,⟨Z1129,(R (R Z4824 u72 72) u90 90),Z1129,Z1129⟩,⟨Z2112,Z5493,Z2112,Z2112⟩,⟨(R u49 Z2926 49),Z7106,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4136 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1364,Z5099,Z1364,Z1364⟩,⟨Z2304,Z5671,Z2304,Z2304⟩,⟨Z3097,(R (R Z7249 u34 34) u98 98),Z3097,Z3097⟩⟩,⟨⟨Z707,(R Z4371 u90 90),Z707,Z707⟩,⟨Z1535,(R Z5223 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2526 113),Z6120,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7448 u34 34) u98 98) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z970,Z4692,Z970,Z970⟩,⟨Z1923,(R Z5337 u90 90),Z1923,Z1923⟩,⟨Z2694,Z6905,Z2694,Z2694⟩,⟨Z3566,Z7686,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1189 24),(R Z4867 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2143,(R Z5526 u90 90),Z2143,Z2143⟩,⟨Z2976,Z7144,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z498 76),(R Z4197 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1394,Z5128,Z1394,Z1394⟩,⟨Z2347,Z5773,Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R (R Z7285 u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4420 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,(R Z5249 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z6208,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z7576 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z1011,(R (R Z4759 u72 72) u102 102),Z1011,Z1011⟩,⟨(R Z2001 u47 47),Z5374,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2750 u118 118),Z6968,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3644,(R (R Z7733 u34 34) u98 98),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27656 ok27656)
