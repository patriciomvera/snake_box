import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408175) (lf 7453286327881157722132) (lf 90117)) (node (lf 12953329817) (lf 963849490866176016) (lf 12953329817) (lf 12953329817)) (node (lf 99740291179273090748661770) (lf 136353267253326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554371817700) (lf 1004410481391730744) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624500363) (lf 3178845) (lf 1044942872669356068) (lf 13624500363)) (node (lf 16040452267) (lf 7084360455804573614104) (lf 16040452267) (lf 16040452267)) (node (lf 134155184259268) (lf 1080981565829988428) (lf 134155184259268) (lf 134155184259268)) (node (lf 13724936103172250566708) (lf 1062972121699680338) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1220629) (lf 878301992559493136) (lf 8117477217419641045042) (lf 1220629)) (node (lf 135802102669491) (lf 8264952078723155656732) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861196) (lf 134153237331976) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2072701) (lf 1044926379994693640) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 16644595832) (lf 9003074065242245660740) (lf 14698111123)) (node (lf 68723570860085) (lf 119852807847976) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 107758515421220) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 8707529812508821061644) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3391803) (lf 8560172037099036901396) (lf 1335435)) (node (lf 10773348927598900822020) (lf 864770298393133072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625468997) (lf 7084387489496965791790) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 129757338239036) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771370446980) (lf 3342691) (lf 765703200144965670) (lf 85771370446980)) (node (lf 32439284424723) (lf 9298023787849274884120) (lf 32439284424723) (lf 32439284424723)) (node (lf 999917328870719638) (lf 8265123242996786741326) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147507) (lf 1099008066416705644) (lf 8121147507) (lf 8121147507))) (node (node (lf 99516071190661) (lf 878307490654584856) (lf 7453367412465659838520) (lf 99516071190661)) (node (lf 66524816023607) (lf 7896134290838605381660) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 909804096918732812) (lf 794719) (lf 794719)) (node (lf 139105067245789) (lf 1062947375842476040) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 1008906383028650038) (lf 8707908153360427843666) (lf 86322065875085)) (node (lf 11806208975238779568160) (lf 98967723868206) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 129749620613156) (lf 16577781959) (lf 16577781959)) (node (lf 3326211) (lf 7231952416195958210572) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 909818389160312868) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 702645109854011416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190289) (lf 8265123228703135580212) (lf 15101190289) (lf 15101190289)) (node (lf 16175177961) (lf 1062957277017636932) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706443) (lf 3424627) (lf 8560172046994641551398) (lf 13892706443)) (node (lf 64325524299827) (lf 8855446045267516456984) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 105014501302310) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 81366276538376) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 878300893853155356) (lf 1062957271447273532) (lf 14429659287)) (node (lf 136901614297269) (lf 12885426216) (lf 136901614297269) (lf 136901614297269)) (node (lf 827459) (lf 747678908379611156) (lf 827459) (lf 827459)) (node (lf 1007735) (lf 127550328635400) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 131954482479180) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 123157382692916) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 1004423674323501094) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326229) (lf 8117450174931155845132) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677860873) (lf 3162451) (lf 1098976173398310948) (lf 1677860873)) (node (lf 102816082649227) (lf 1116976278524985368) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698602707) (lf 963875879145537600) (lf 14698602707) (lf 14698602707)) (node (lf 16443662547) (lf 1098987168514957382) (lf 16443662547) (lf 16443662547))) (node (node (lf 1319057) (lf 3391869) (lf 882803388063383602) (lf 1319057)) (node (lf 101716973740181) (lf 95667980976156) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 107758515421192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410180968632) (lf 97859890610184) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828750302635278484) (lf 12215148598) (lf 7453376426261984362564) (lf 828750302635278484)) (node (lf 67623924949035) (lf 1080962874132037672) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 1004423673115541524) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 1044946171204288520) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 1080987068958376032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 138550948364346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 1044928579018416170) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 8707908114877520871436) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3162419) (lf 828743699323617300) (lf 286739)) (node (lf 15101075617) (lf 98965710602256) (lf 15101075617) (lf 15101075617)) (node (lf 120410416439435) (lf 136353804124246) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 1044940129259290680) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143965709) (lf 3342685) (lf 1098987168514752548) (lf 42333143965709)) (node (lf 12953444497) (lf 8264952076524132401176) (lf 12953444497) (lf 12953444497)) (node (lf 1098999269451923604) (lf 1080983764853276748) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443662517) (lf 1044956066809110620) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836929063844724740) (lf 981891930814890000) (lf 9002956961756329164850) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 837755297698627612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 666609717040283660) (lf 15101305051) (lf 15101305051)) (node (lf 70926889492541) (lf 93462515236872) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618171440365453450) (lf 963877534318641198) (lf 8707809067571555745862) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 1008919572671741992) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 111063492804644) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 882782497342259212) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 9002902902068126203924) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 7896134284241535614992) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 9150404814656219037748) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 1004411581708681284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154255887) (lf 3244397) (lf 7453286337776762372134) (lf 3154255887)) (node (lf 102816619602099) (lf 1116976278525280280) (lf 102816619602099) (lf 102816619602099)) (node (lf 794711) (lf 9150566962934502342742) (lf 794711) (lf 794711)) (node (lf 7986798679) (lf 765688905285599240) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 963859940656201752) (lf 8560181064089500958776) (lf 10537312389)) (node (lf 35737953542185) (lf 8855401011470265925660) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 990868890211549196) (lf 1843423) (lf 1843423)) (node (lf 141304224653533) (lf 891813885987192840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 864793393975787578) (lf 9003074085033454960744) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 11677564974) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 134155384815652) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 8707691942095406694412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1098969576328445988) (lf 1105927)) (node (lf 31338833174537) (lf 8855139800492854706200) (lf 31338833174537) (lf 31338833174537)) (node (lf 15034073232) (lf 9150449851752004452406) (lf 15034073232) (lf 15034073232)) (node (lf 17248952553) (lf 1098986069003329604) (lf 17248952553) (lf 17248952553))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 8707908129171172032550) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 9298239960631389061144) (lf 33538930286629) (lf 33538930286629)) (node (lf 50033349713947) (lf 81370235961352) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445950943288) (lf 828743699054886920) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 1044943972181000252) (lf 14429642887)) (node (lf 106115288703129) (lf 14630469672) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892581) (lf 828743701672427540) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 909834881834975240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 138551552344140) (lf 1319067) (lf 1319067)) (node (lf 125357547602052) (lf 102266795671606) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742795) (lf 1062954526560845862) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 7453376395475658784780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138699) (lf 3293523) (lf 1044936275599491108) (lf 1138699)) (node (lf 1053944579064422562) (lf 100065759117336) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569875) (lf 1116998268757835840) (lf 14698569875) (lf 14698569875)) (node (lf 16846315731) (lf 1004423676739420234) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570256915) (lf 3539325) (lf 1098976173398392882) (lf 5570256915)) (node (lf 101167217918100) (lf 105563585773596) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956382669815962) (lf 122608834625544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 108856349065224) (lf 8255332411) (lf 8255332411))) (node (node (lf 101165808427158) (lf 1335372) (lf 9002902928456405270596) (lf 101165808427158)) (node (lf 138001260109995) (lf 1116992771199516712) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 1062972117538930708) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 1062964968028782600) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 1117024662070427760) (lf 6509830173) (lf 6509830173)) (node (lf 860231) (lf 131954281152576) (lf 860231) (lf 860231)) (node (lf 68727060930637) (lf 882810542271004722) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162407) (lf 801722100888141844) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 909808493555843092) (lf 1204357)) (node (lf 417827) (lf 113259361976336) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 136354072559706) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 122608700391484) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474035109892) (lf 3473761) (lf 1098989367538040868) (lf 9887797112474035109892)) (node (lf 12886327440) (lf 8264961083723387158552) (lf 12886327440) (lf 12886327440)) (node (lf 7986667603) (lf 1117015860944044108) (lf 7986667603) (lf 7986667603)) (node (lf 16712114405) (lf 1098999263142862940) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190675) (lf 10939990040) (lf 9003074055346641010738) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 8265006121918684200988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 765688908842614796) (lf 14832853149) (lf 14832853149)) (node (lf 68726792364093) (lf 1062942977795899400) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 107214463926324) (lf 8560235117180634153034) (lf 33537050976269)) (node (lf 516155) (lf 1008926169741606952) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 115455096930340) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 1062926485121433612) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 8560280123490093989908) (lf 2483101701)) (node (lf 100617059360903) (lf 8855401004873196158992) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893198023) (lf 7896071253637961613364) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706664) (lf 945863686705791044) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154239495) (lf 3285391) (lf 8707691956389057855526) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 9150512885654113337368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 712729) (lf 9298167937122211463254) (lf 712729) (lf 712729)) (node (lf 16712130775) (lf 882782497342062600) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 8560280143281303289912) (lf 1237015)) (node (lf 66524279119913) (lf 9150593952646429409308) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 1062926485121916940) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975708) (lf 1044936275599491080) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 1116999922454822970) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 138550143057966) (lf 1597507) (lf 1597507)) (node (lf 7584161833) (lf 105014501015590) (lf 7584161833) (lf 7584161833)) (node (lf 3375377) (lf 945832893065166860) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79187223900077411688054791) (lf 3260747) (lf 828760191729549348) (lf 79187223900077411688054791)) (node (lf 57728185999397) (lf 819738698689347608) (lf 57728185999397) (lf 57728185999397)) (node (lf 16107962512) (lf 9150449853951027707962) (lf 16107962512) (lf 16107962512)) (node (lf 8255348851) (lf 945864779774967878) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224988445433233416) (lf 3408249) (lf 8560118005998136262698) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 864776894657396764) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 105014500835336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 909808493555515400) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338296188949) (lf 102265520603176) (lf 1098989367538040892) (lf 31338296188949)) (node (lf 864792845495992472) (lf 16912449576) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1876131) (lf 1004410478975811604) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 1098986069003108360) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 981902379597906006) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 123157516910646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 882810541734133802) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 7748542315054057996300) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597722763) (lf 3211609) (lf 111055640952868) (lf 9597722763)) (node (lf 1433647) (lf 113259898847256) (lf 1433647) (lf 1433647)) (node (lf 14832787605) (lf 9298167925027583557696) (lf 14832787605) (lf 14832787605)) (node (lf 66528306159669) (lf 1062972121162809418) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12013707411) (lf 3441023) (lf 8560172053591711318066) (lf 12013707411)) (node (lf 1499191) (lf 119857237147676) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 115455096930312) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 129749620129800) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 14362632278) (lf 8707773037675025088580) (lf 6107144219)) (node (lf 1126004372998078634) (lf 105558217064488) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258149) (lf 93464864047140) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 1062977062656868360) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 6641512492847125954576) (lf 4362346513) (lf 4362346513)) (node (lf 565257) (lf 14362001484) (lf 565257) (lf 565257)) (node (lf 13429788191944845590604) (lf 1044957721042681906) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3457321) (lf 1044916484390027284) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1062930883168141332) (lf 1204359)) (node (lf 10773132748219717271556) (lf 131951059927056) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 42336231399437) (lf 138553498501216) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 127550328660028) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 3162467) (lf 1098999263142838308) (lf 702640716170477700)) (node (lf 131954281660560) (lf 864774696439644184) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164807) (lf 8043744299713359953998) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549813) (lf 1099005865245966440) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 819744752580083736) (lf 990893079265771576) (lf 12147925139)) (node (lf 31339772813337) (lf 981870486714155036) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218653) (lf 882810539720867852) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 891810587452260360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 837769597188259894) (lf 8707908148962381332554) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 1117015860944044072) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 127556167467044) (lf 15638257863) (lf 15638257863)) (node (lf 3260675) (lf 8560036924712169029644) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 801731996492808228) (lf 4630618117)) (node (lf 819750800901554310) (lf 702645107438092312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165199) (lf 981883680853688372) (lf 13893165199) (lf 13893165199)) (node (lf 16175194345) (lf 1004423676336767044) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 3457393) (lf 1062940778772791334) (lf 9731956871)) (node (lf 31339638579237) (lf 8265123213309972791320) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120967193) (lf 9298276025712291807322) (lf 8120967193) (lf 8120967193)) (node (lf 16577781975) (lf 990868890009567240) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 1135014318682636312) (lf 909834881834975292) (lf 5838921751)) (node (lf 66524816023577) (lf 11677319208) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564941984) (lf 105013292859412) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056891) (lf 108856349261832) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 117660831105100) (lf 270359) (lf 270359)) (node (lf 680003) (lf 12080218164) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 909832139229970470) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522833) (lf 1098955282677465100) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 909824986230177828) (lf 13355901063)) (node (lf 1400875) (lf 963853888912687128) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421186) (lf 9298167921729048674362) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7718199347) (lf 1044943972181205062) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956877) (lf 3539321) (lf 8560181056392919564330) (lf 9731956877)) (node (lf 64325524299797) (lf 1008892084880736284) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733373595) (lf 97862910623752) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 1062930883167813640) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3825410057) (lf 136350381572136) (lf 1098999263142838332) (lf 3825410057)) (node (lf 1116998273120780440) (lf 927840484519739432) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892515) (lf 1004413777510744084) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 1062958370958917640) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 1135024766928781398) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 105565599039546) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726059) (lf 909820589593149482) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 9002920912068589207564) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476787339) (lf 3391835) (lf 134148203708452) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 131951596797976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482309) (lf 981897974504865868) (lf 16443482309) (lf 16443482309)) (node (lf 112434676557187077582389300) (lf 1004423677276291154) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013756563) (lf 878285499884830736) (lf 8117459203021131530290) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 138548935098396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 127550328922120) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 828753594659684360) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 15033983072) (lf 8560280149878373056580) (lf 10537361547)) (node (lf 35738222026805) (lf 1116998268757737512) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 105015708942372) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 666609714691473420) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813393) (lf 85771570872336) (lf 10805813393) (lf 10805813393)) (node (lf 50033081294923) (lf 16643981388) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399416036) (lf 1098976173398679602) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260715) (lf 7453232284685629177876) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 7748434233061047418900) (lf 155653)) (node (lf 15100813465) (lf 1008885487810969616) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233316286277107722) (lf 119861129461846) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573168868) (lf 1004411580903374904) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 1062957271447273508) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 810731500911099928) (lf 11745419407) (lf 11745419407)) (node (lf 120960373522580) (lf 1117010363385823308) (lf 120960373522580) (lf 120960373522580)) (node (lf 139104933028083) (lf 1098993770618060882) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004497941) (lf 107212048007184) (lf 8560199075189475590194) (lf 29139004497941)) (node (lf 101717107859607) (lf 8855247889082935050268) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839366271999406604316) (lf 134148203995144) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727732019261) (lf 1062940778772611080) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627467) (lf 16912769148) (lf 8560199086184591867974) (lf 12550627467)) (node (lf 68723570860061) (lf 123151745384488) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 122608700391460) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 747674506507878412) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597579) (lf 3440955) (lf 8707745989688981749780) (lf 1597579)) (node (lf 1368103) (lf 963849490866470928) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 9298023799943902789678) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 134148203995196) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571798148) (lf 3178857) (lf 8560054953404329705510) (lf 85771571798148)) (node (lf 63225878470707) (lf 963853888912982040) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951382) (lf 8855419053356566134862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147495) (lf 666609712007053320) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876933) (lf 89620398833688) (lf 8117450199120411656248) (lf 10268876933)) (node (lf 31339772715033) (lf 8043708243428550230044) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 1004413776973873164) (lf 778331) (lf 778331)) (node (lf 139105067180253) (lf 1098976173398310920) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230797) (lf 1008913531129298998) (lf 9003056058540317540434) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 100067235512366) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 129757338239012) (lf 16577781927) (lf 16577781927)) (node (lf 3457287) (lf 7453313345080875483148) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 990883183660941348) (lf 13221601413)) (node (lf 31338833174565) (lf 7895909108658213191704) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174932113) (lf 8855446060660679245876) (lf 16174932113) (lf 16174932113)) (node (lf 17248952557) (lf 1062957271447494724) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 3178869) (lf 8560181054193896308774) (lf 11745222791)) (node (lf 29140480991253) (lf 9150593950447406153752) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626206978123) (lf 76972189384712) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121131113) (lf 747678904554258440) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282159251) (lf 107212853313564) (lf 1098986069003108412) (lf 12282159251)) (node (lf 106115288719513) (lf 622632) (lf 106115288719513) (lf 106115288719513)) (node (lf 876647) (lf 1004393986301149204) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 129749620326408) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 136352529055820) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 131953475846196) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 1044940128051331110) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424537) (lf 8560172032700990390284) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751602697) (lf 3195219) (lf 101159096746020) (lf 2751602697)) (node (lf 129205167055019) (lf 1134990677302902808) (lf 129205167055019) (lf 129205167055019)) (node (lf 16309215443) (lf 981890277923455040) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 945866978798223434) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3416479) (lf 909824986230259762) (lf 1204243)) (node (lf 134702591025331) (lf 98966515908636) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191345281055680184474) (lf 122608700391432) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 101158828146696) (lf 2056315) (lf 2056315))) (node (node (lf 87971199107220) (lf 12483584058) (lf 8117459212916736180292) (lf 87971199107220)) (node (lf 94905178124558541550665754) (lf 1135006070465789992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 1044916484390510612) (lf 1990819) (lf 1990819)) (node (lf 1958079) (lf 1062960569982205960) (lf 1958079) (lf 1958079))) (node (node (lf 2214830105) (lf 1117015863829921888) (lf 2214830105) (lf 2214830105)) (node (lf 581701) (lf 12885524544) (lf 581701) (lf 581701)) (node (lf 15772246187) (lf 1098971775352168490) (lf 15772246187) (lf 15772246187)) (node (lf 3260709) (lf 9003056020057410568204) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 9002839851673342902292) (lf 77978150488493595035746308)) (node (lf 303139) (lf 100065222246416) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 138552827412566) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 1044957721445335096) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 990902974870536228) (lf 9887580933094851559428)) (node (lf 16174817455) (lf 9150395792063801491480) (lf 16174817455) (lf 16174817455)) (node (lf 134155184144532) (lf 1117012562409111628) (lf 134155184144532) (lf 134155184144532)) (node (lf 139104933028069) (lf 1044957723861254236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836931262867980292) (lf 1008913528579162128) (lf 8560280139982768406578) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 8264979100320919928860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 105012755988492) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 882798990016725000) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 8560280150977884684358) (lf 1286173)) (node (lf 68723570810909) (lf 1008923970718318632) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611204) (lf 111057050353700) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17248952545) (lf 909804095509135372) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3375425) (lf 8560199058696801173524) (lf 1089541)) (node (lf 56628003266567) (lf 8043708236831480463376) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322848423038629232654) (lf 8264979113515059462196) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657386792662171752) (lf 909834889686761540) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301739535) (lf 3260781) (lf 9002812839971183280166) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 1134990677303197720) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967255) (lf 9298140915524447191126) (lf 8120967255) (lf 8120967255)) (node (lf 7986667575) (lf 801717702841434120) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 963877532842246168) (lf 8117477220718175928376) (lf 12147990677)) (node (lf 35737953542169) (lf 9298122869240100470812) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 1004423672578670604) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 909828284765110280) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 720662262378037388) (lf 107214866579514) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526433) (lf 117659421818926) (lf 12953526433) (lf 12953526433)) (node (lf 8121032807) (lf 860280998456541222) (lf 8121032807) (lf 8121032807)) (node (lf 3260685) (lf 882782497342455820) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 801734195516096548) (lf 2617319431)) (node (lf 57728185999399) (lf 9297861658262689251352) (lf 57728185999399) (lf 57728185999399)) (node (lf 16107815056) (lf 9298023804341949300790) (lf 16107815056) (lf 16107815056)) (node (lf 1974505) (lf 1099000917779185732) (lf 1974505) (lf 1974505))) (node (node (lf 1187857) (lf 3342709) (lf 9003056034351061729318) (lf 1187857)) (node (lf 33538930286613) (lf 10469310492) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 122605478772744) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554793) (lf 81367887151112) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 1116999920441557020) (lf 945866977925742652) (lf 14429905047)) (node (lf 136902151184565) (lf 15033172008) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925349) (lf 122605479100436) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 990899676335603720) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 963883583041880142) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1062972118746890278) (lf 7315742763) (lf 7315742763)) (node (lf 3440925) (lf 7748524300655548481548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2885787659) (lf 3342675) (lf 1062950674377408548) (lf 2885787659)) (node (lf 1053937981793255562) (lf 102264782405656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 1135012667535753280) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 1044946171204460618) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 3359103) (lf 7305793456577180106802) (lf 5570453523)) (node (lf 134152768102578) (lf 10469605404) (lf 134152768102578) (lf 134152768102578)) (node (lf 1810525) (lf 111057050353672) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 111055640756232) (lf 8255135803) (lf 8255135803))) (node (node (lf 101165808427156) (lf 1597516) (lf 7748542345840383574084) (lf 101165808427156)) (node (lf 138001260109979) (lf 864793387331960872) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 1099000914557960212) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 1098993765584617480) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214797329) (lf 1135043458626453624) (lf 2214797329) (lf 2214797329)) (node (lf 581641) (lf 136352327729216) (lf 581641) (lf 581641)) (node (lf 13429788193594314408036) (lf 882803389875388466) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211559) (lf 828743699055018004) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 945837291111677972) (lf 1335429)) (node (lf 1368227) (lf 117657408552976) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 138553095848026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 111057050353724) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797112474236461060) (lf 3490145) (lf 1044950569250865188) (lf 9887797112474236461060)) (node (lf 16107700398) (lf 9150404799263056248856) (lf 16107700398) (lf 16107700398)) (node (lf 5839151127) (lf 1135030259721961548) (lf 5839151127) (lf 5839151127)) (node (lf 16712114357) (lf 1099000919389798492) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876947) (lf 13087473688) (lf 882806686598266936) (lf 10268876947)) (node (lf 1515577) (lf 9150449837458353291292) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 860288693293219852) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 828760191729549320) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 963877534721294388) (lf 8707809069770579001418) (lf 51129237020685)) (node (lf 516151) (lf 1080983764853276712) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 122609640030244) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 1098955282677268492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 8707908119275567382548) (lf 4630585349)) (node (lf 127005875364007) (lf 9298122862643030704144) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714443) (lf 8265006135112823734324) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107241) (lf 945863680263340100) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301723143) (lf 3375473) (lf 909818389160493094) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 8265105198911463276568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120885273) (lf 8855446081551400173658) (lf 8120885273) (lf 8120885273)) (node (lf 16712130743) (lf 891789696731021320) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 1080971123154092056) (lf 8707908139066776682552) (lf 3691192343)) (node (lf 66524279119897) (lf 9298167905236374257692) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 1062972117002059788) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606910172) (lf 1062950674377408520) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990878240020267148) (lf 1116999922857476160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 100067638165556) (lf 565315) (lf 565315)) (node (lf 8121032745) (lf 882810541465698342) (lf 8121032745) (lf 8121032745)) (node (lf 3440913) (lf 990868890009960460) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 97860561813540) (lf 11208351879)) (node (lf 57727112224777) (lf 864774695634141208) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 9298023806540972556346) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 990900776048754758) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 3424633) (lf 1044928579018129450) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 85767007567900) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 91265840758792) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 945837291111350280) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759285257) (lf 117660831105064) (lf 1044950569250865212) (lf 31337759285257)) (node (lf 1116998273120780468) (lf 819754091852234792) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925351) (lf 891794096455729172) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 909835981346619400) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 1008923977362178134) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 131953610063926) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 882798991828877354) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 8117477196528920117260) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10403029131) (lf 3277145) (lf 120952453562404) (lf 10403029131)) (node (lf 25841409253391) (lf 117657945423896) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443400389) (lf 9298239982621621616704) (lf 16443400389) (lf 16443400389)) (node (lf 68727597867061) (lf 1098989367538212938) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 3473791) (lf 8707746006181656166450) (lf 14161191059)) (node (lf 31339772796967) (lf 123155772080156) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 120952655151112) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980598971) (lf 134148203511816) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 14362894422) (lf 9002920942854914785348) (lf 3959644179)) (node (lf 1126004372998078618) (lf 963875879145439272) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 122606955348004) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 1099005860212703240) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 684626313297985552) (lf 6509830161) (lf 6509830161)) (node (lf 7046995977) (lf 14630469708) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314358860) (lf 1062972119552196658) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3162411) (lf 1098959680723779604) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1098959680723976212) (lf 1335431)) (node (lf 10773348927599102173218) (lf 136349106503696) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59929625469003) (lf 136355548954736) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 127550328922172) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 3228003) (lf 1062977062656868388) (lf 702640716170477700)) (node (lf 16107700368) (lf 7896071238244798824472) (lf 16107700368) (lf 16107700368)) (node (lf 118211661586583) (lf 8855401038958056620110) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 1099005860212703327) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657349) (lf 878301993096364056) (lf 1044936275599523896) (lf 86321931657349)) (node (lf 66524279136309) (lf 1008892084881031196) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 882782499154460684) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 945853783786012680) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280076) (lf 878307492667850806) (lf 9003056054142271029322) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1135030259721961512) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 127550328922148) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 801717703512834060) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 828753594659684388) (lf 2483200005)) (node (lf 1035927981531652258) (lf 85772107743256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714383) (lf 1008905279020564532) (lf 16040714383) (lf 16040714383)) (node (lf 16175194345) (lf 1044942878508122180) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 3482023) (lf 1098969576328626214) (lf 11745239183)) (node (lf 64325255864371) (lf 8855419023669752184856) (lf 64325255864371) (lf 64325255864371)) (node (lf 991257) (lf 9150666047623862812768) (lf 991257) (lf 991257)) (node (lf 16577781943) (lf 1044912086343319560) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 89620666974236) (lf 945863679390810172) (lf 10268893331)) (node (lf 66524279021593) (lf 12080021544) (lf 66524279021593) (lf 66524279021593)) (node (lf 843877) (lf 81370236092436) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 111055640952840) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 119859854393420) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 113261777895476) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 909818390569893926) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178773) (lf 7305793435686459179020) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 945853783786012708) (lf 13356032135)) (node (lf 58827831894059) (lf 981868287690604568) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470404365078690807826) (lf 9150666026733141884986) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 111830139851395719213236274) (lf 1044957722384859206) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187983) (lf 3187075) (lf 9003056036550084984874) (lf 1187983)) (node (lf 64324987297813) (lf 1080949679992406044) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 105015708942344) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284664) (lf 1098959680723648520) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84626873552489231146975240) (lf 11678277678) (lf 1062977062656868412) (lf 84626873552489231146975240)) (node (lf 1116998273120764056) (lf 963869282075574312) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1990891) (lf 945837291984273428) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 1098987168514752520) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 12482871354) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 945849386612178986) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 8560235083095773691916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624270987) (lf 3473755) (lf 891820483057057828) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 136349643374616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832672917) (lf 1008919572671742028) (lf 14832672917) (lf 14832672917)) (node (lf 13724936103172250681396) (lf 1044950569250971730) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161240211) (lf 10939924496) (lf 8560181060790966075442) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 810733699934355484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 127558314950664) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250171) (lf 91263491948552) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 16107462768) (lf 8707854102468317904964) (lf 12550643867)) (node (lf 35738222026781) (lf 1135012667535654952) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 101161445556260) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 7231790286609372577804) (lf 8657838145) (lf 8657838145))) (node (node (lf 12953329821) (lf 9664004112) (lf 12953329821) (lf 12953329821)) (node (lf 58829979623499) (lf 16912449612) (lf 58829979623499) (lf 58829979623499)) (node (lf 1135039063399416036) (lf 101161445589048) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3309867) (lf 8560036929110215540756) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3506479) (lf 8560090972305744085012) (lf 286725)) (node (lf 12953329809) (lf 1134986279256391696) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 123159664394326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 909828286174543928) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3277149) (lf 1098986069003108388) (lf 1155085)) (node (lf 16040452263) (lf 7896017195049270280216) (lf 16040452263) (lf 16040452263)) (node (lf 134155184259220) (lf 1135024762163740748) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712114419) (lf 1098993765584724050) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 927848735286345744) (lf 9002920932959310135346) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 9297969746852769595420) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441861148) (lf 134155384815624) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558077) (lf 1098969576328445960) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111115) (lf 16913031292) (lf 8707773038774536716358) (lf 14698111115)) (node (lf 35738221977629) (lf 136347495530536) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 108864469516324) (lf 16443613413) (lf 16443613413)) (node (lf 17249018097) (lf 828739301008506892) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3473723) (lf 9002893894868871446548) (lf 1335443)) (node (lf 30239724216359) (lf 981863889644388368) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 7084369478396991160372) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855513644349823500462) (lf 891820491177246788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 3211625) (lf 801731997163995174) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 981868287690899480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553853078) (lf 8265123247394833252438) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147479) (lf 76968229961736) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147957909) (lf 107212584878104) (lf 8560172056890246201400) (lf 12147957909)) (node (lf 66524279136297) (lf 8043744272225569259548) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 945860934504169484) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 101159096745992) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 1116992774085738550) (lf 8707908158857985982556) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 102266258800686) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 134153237332004) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 8117396131735627300876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 1044926379994693668) (lf 13221666949)) (node (lf 22542605918217) (lf 8043483061248158040088) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079569) (lf 9298167918430513791028) (lf 16175079569) (lf 16175079569)) (node (lf 17248952557) (lf 1062972120760156228) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 3228021) (lf 7748542329347709157414) (lf 13892706439)) (node (lf 64324987412517) (lf 9298167903037351002136) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398212635) (lf 81368088477704) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121131065) (lf 765693303332175880) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 909835981346619452) (lf 14429642899)) (node (lf 136902151184567) (lf 13825065000) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 765693306889125908) (lf 942187) (lf 942187)) (node (lf 974959) (lf 134148203708424) (lf 974959) (lf 974959))) (node (node (lf 778255) (lf 138546787221539) (lf 778255) (lf 778255)) (node (lf 11953940561512599404548) (lf 136351522422836) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136355549880548) (lf 1044926379995160614) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490073) (lf 8707745985290935238668) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2751668233) (lf 3227987) (lf 882806686598234148) (lf 2751668233)) (node (lf 129204361715851) (lf 95667712540696) (lf 129204361715851) (lf 129204361715851)) (node (lf 14430134419) (lf 1008911876090331200) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1004418179181199434) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 3441021) (lf 990889780730888242) (lf 3422724115)) (node (lf 134702322573461) (lf 100066027552796) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 108864469516296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 4026826760) (lf 8389615707) (lf 8389615707))) (node (node (lf 828750302635278484) (lf 12886237248) (lf 8560181070686570725444) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 864791188308672552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1597603) (lf 1044957719029415956) (lf 1597603) (lf 1597603)) (node (lf 9445859000902036996286) (lf 1098989367538040840) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 1117015865977405536) (lf 2214830097) (lf 2214830097)) (node (lf 7047012421) (lf 117660629778496) (lf 7047012421) (lf 7047012421)) (node (lf 9224444023324234301610) (lf 1099000916034355242) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 9003074034455920082956) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 882786895388966932) (lf 1106053)) (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 123159932829786) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 107764957872188) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797105876965343236) (lf 3375457) (lf 1044946171204288548) (lf 9887797105876965343236)) (node (lf 16174669969) (lf 7084369463003828371480) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 1135026961187029068) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 1062970465587028060) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931263069331460) (lf 1116999919636250640) (lf 9003001997752602951730) (lf 10182836931263069331460)) (node (lf 9076653869361651925142) (lf 9150422815860589019164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 76972189581324) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 891806189405683720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025421) (lf 1116999921649516590) (lf 8707908146763358076998) (lf 33537051025421)) (node (lf 1564735) (lf 1117010363385823272) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 122609103093796) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 990868890009763852) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3408193) (lf 8707773011286746021908) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 8043744265628499492880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920488879339945998) (lf 9297996781644673400884) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 909834883244310596) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154239499) (lf 3309933) (lf 7231952430489609371686) (lf 3154239499)) (node (lf 8929061901273753084066) (lf 8043708241229526974488) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510272537) (lf 8855446079352376918102) (lf 6510272537) (lf 6510272537)) (node (lf 16712130803) (lf 828739301008310280) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925125) (lf 981891931351760920) (lf 8560199078488010473528) (lf 12147925125)) (node (lf 66524816023605) (lf 8265123215508996046876) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 1044912086343999500) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 945857082320945160) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117288054694580748428) (lf 1008913531397734458) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17248559289) (lf 123156980039726) (lf 17248559289) (lf 17248559289)) (node (lf 8121098345) (lf 860285396503117862) (lf 8121098345) (lf 8121098345)) (node (lf 3293453) (lf 891789696731414540) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 93462515236900) (lf 4764803079)) (node (lf 57727112241161) (lf 10200875032) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429406352) (lf 981884780365316150) (lf 131956429406352) (lf 131956429406352)) (node (lf 2105585) (lf 909835982755938374) (lf 2105585) (lf 2105585))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 9002812842170206535722) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 810733698323644444) (lf 64325524332597) (lf 64325524332597)) (node (lf 104575551798932480008470554) (lf 6375637000) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554745) (lf 882786895388639240) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7896026202252887867526) (lf 1135014318951071772) (lf 1044946171204288572) (lf 7896026202252887867526)) (node (lf 136901614280857) (lf 16107044904) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990885) (lf 882810540257738772) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 1044942872669356040) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1008919579315667022) (lf 1319055) (lf 1319055)) (node (lf 5839118407) (lf 12214435894) (lf 5839118407) (lf 5839118407)) (node (lf 7449960523) (lf 1098983323579875366) (lf 7449960523) (lf 7449960523)) (node (lf 3473693) (lf 8560181039900245147660) (lf 3473693) (lf 3473693)))) (node (node (node (lf 5033271307) (lf 3424599) (lf 1098979471933243428) (lf 5033271307)) (node (lf 1053944578863022218) (lf 105563317338136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832787653) (lf 8043744292016778559552) (lf 14832787653) (lf 14832787653)) (node (lf 16309182643) (lf 1044957722653294666) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 3383707) (lf 7453367409167124955186) (lf 10134659219)) (node (lf 134152566751380) (lf 113260167282716) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332555817037) (lf 122609103093768) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599027) (lf 120952453365768) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 13825761358) (lf 8117477227315245695044) (lf 1269787)) (node (lf 138001260044443) (lf 102259682132008) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852597349) (lf 105014500835364) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 1044956066809085960) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346521) (lf 684626310882066448) (lf 4362346521) (lf 4362346521)) (node (lf 7047012361) (lf 138551351017536) (lf 7047012361) (lf 7047012361)) (node (lf 13429734148749317144652) (lf 1004410480989077554) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3375401) (lf 81367887282196) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 990873288056471572) (lf 1597573)) (node (lf 1400995) (lf 119856431841296) (lf 1400995) (lf 1400995)) (node (lf 51132458688581) (lf 131956428636256) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194343) (lf 122609103093820) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 3514795) (lf 1044956066809085988) (lf 86321394720907)) (node (lf 16107552912) (lf 7084387477402337886232) (lf 16107552912) (lf 16107552912)) (node (lf 65426780905495) (lf 1135039055815114828) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 1062977062656868447) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626131) (lf 878297595049787416) (lf 909828284765143096) (lf 99516339626131)) (node (lf 35737953558581) (lf 9298023790048298139676) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 828739303625916428) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 97860561813512) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 1008913530995081268) (lf 8560280153176907939914) (lf 51131384569877)) (node (lf 516143) (lf 1135026961187029032) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 120952655151140) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 6567788564747913576460) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 9003056024455457079316) (lf 1409392645)) (node (lf 127005338427527) (lf 8265123208911926280208) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893197967) (lf 9150449850652492824628) (lf 13893197967) (lf 13893197967)) (node (lf 16175194349) (lf 1004418178778546244) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301985295) (lf 3408241) (lf 990883183661121574) (lf 5301985295)) (node (lf 1482805) (lf 9150548914451132366872) (lf 1482805) (lf 1482805)) (node (lf 991329) (lf 9150593986731289870426) (lf 991329) (lf 991329)) (node (lf 16577880279) (lf 909804095508938760) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 1116982327987077144) (lf 9003056044246666379320) (lf 5838675991)) (node (lf 35737953443865) (lf 9150666010240467468316) (lf 35737953443865) (lf 35737953443865)) (node (lf 17248821469) (lf 1098983321835044876) (lf 17248821469) (lf 17248821469)) (node (lf 1139548161054703836) (lf 1098979471933243400) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489035404) (lf 1135012667535679552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 581699) (lf 102266661453876) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 882796792805621798) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457297) (lf 1044912086343712780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 882803388063301668) (lf 13355835527)) (node (lf 57728185999369) (lf 83567984312344) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 1008908577555447866) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 1004423676470984774) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 3449251) (lf 7305793452179133595690) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 963856087935942684) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139091) (lf 122606686879752) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 990873288056143880) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677893641) (lf 123156241842216) (lf 1044956066809086012) (lf 1677893641)) (node (lf 9150449853405433594008) (lf 864790088797028392) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1990887) (lf 1004411578487455764) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 945864778902454280) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 1080981571400237142) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 136351656640566) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 1004410480452206634) (lf 16846266603) (lf 16846266603)) (node (lf 3408159) (lf 8560199054298754662412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11476770955) (lf 3342681) (lf 127550328635428) (lf 11476770955)) (node (lf 61026049810471) (lf 119856968712216) (lf 61026049810471) (lf 61026049810471)) (node (lf 14161584277) (lf 9298276011418640646208) (lf 14161584277) (lf 14161584277)) (node (lf 66528306044981) (lf 1099000918181838922) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12013723795) (lf 3506559) (lf 9002893911361545863218) (lf 12013723795)) (node (lf 65424767508531) (lf 131951865233436) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398229021) (lf 122610311200776) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315739) (lf 765703198936973320) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 14631067738) (lf 8560235113882099269700) (lf 6107389979)) (node (lf 1126004372998013082) (lf 1008911876090232872) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693637) (lf 105015306240036) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 1099008059235991560) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 8043465042451602014224) (lf 6510092321) (lf 6510092321)) (node (lf 860169) (lf 15033172044) (lf 860169) (lf 860169)) (node (lf 139104396091627) (lf 1098976173398417458) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195179) (lf 6567788569145960087572) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 7305793440084505690132) (lf 1597575)) (node (lf 10773348921001831055364) (lf 7896017190651223769104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132458688525) (lf 138554572243056) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943791) (lf 127558314950716) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174300680324) (lf 3260771) (lf 1099005860212703268) (lf 79174300680324)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 9150548944137946316878) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 1099005867393450088) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516339658901) (lf 837759151089598488) (lf 1098979471933276216) (lf 99516339658901)) (node (lf 35737953558569) (lf 1116978477548535836) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520860) (lf 1004410478438940684) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792886373586534460) (lf 990889780730806280) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663780156267462668) (lf 107214598144054) (lf 9003074068540780544074) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 1135039055815114792) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 127558314950692) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 7231925394598193938444) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 91263491948580) (lf 4630683653)) (node (lf 1035923583015338118) (lf 6862891440528599253016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 1135006070465986612) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974511) (lf 1044942872669577284) (lf 1974511) (lf 1974511))) (node (node (lf 13892722831) (lf 3506545) (lf 7305793449980110340134) (lf 13892722831)) (node (lf 33538661834789) (lf 9150566928849641881624) (lf 33538661834789) (lf 33538661834789)) (node (lf 1549304248956272664) (lf 9298276029010826690656) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16577650871) (lf 1062926485121237000) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893319) (lf 10940022812) (lf 990899676335603772) (lf 10268893319)) (node (lf 106115288719541) (lf 12214255656) (lf 106115288719541) (lf 106115288719541)) (node (lf 876645) (lf 122605478903828) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 115454224334856) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 123156241842252) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 117659824472116) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 945860936248999974) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277077) (lf 7453367388276404027404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 891803995751956615) (lf 3490127) (lf 990889780730806308) (lf 891803995751956615)) (node (lf 10994736874783047434250) (lf 1008889885857480728) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512451469747699730) (lf 9298276008120105762874) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896691) (lf 1062958370959122502) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715085) (lf 3219847) (lf 828760191998033970) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 1116978477548240924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410684874907) (lf 101161445556232) (lf 120410684874907) (lf 120410684874907)) (node (lf 1121531563521933496) (lf 91262015537160) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715094462613) (lf 12080930868) (lf 1099005860212703292) (lf 101715094462613)) (node (lf 1531963) (lf 981883680853491752) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1004418175557320724) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 945866977925742600) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 1117012567442522202) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 123157785346106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 1004418177033715754) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 8560280119092047478796) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476885643) (lf 3490139) (lf 909834881834975268) (lf 11476885643)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (node (lf 16443482261) (lf 981902372551442508) (lf 16443482261) (lf 16443482261)) (node (lf 13724918087124272316468) (lf 1044957723190165586) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161436819) (lf 13087408144) (lf 9002902918560800620594) (lf 14161436819)) (node (lf 101717107957927) (lf 7600869292068403839004) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 129749620613128) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 882796790993436680) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 16107724912) (lf 8707908145663846449220) (lf 14698127515)) (node (lf 68723839311931) (lf 113254932774952) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 12818284580) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 7453151215494289850380) (lf 17249050873) (lf 17249050873))) (node (node (lf 15100813469) (lf 810727101253877776) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385855918146) (lf 119860592590926) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 131957302051044) (lf 882810542673657912) (lf 131957302051044) (lf 131957302051044)) (node (lf 3326251) (lf 801722101559345172) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155659) (lf 3522863) (lf 9002812830075578630164) (lf 155659)) (node (lf 15100813457) (lf 95667175669776) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 131955757547606) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 990896933730746424) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143932939) (lf 3293533) (lf 1044943972181000228) (lf 42333143932939)) (node (lf 8781505959233624260750) (lf 8043591147639215128600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134154513055892) (lf 1008926169741606988) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980549875) (lf 1099000918718709842) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836931263069331474) (lf 963877532305375248) (lf 8560235103986494619698) (lf 10182836931263069331474)) (node (lf 135802102669463) (lf 8264961085922410414108) (lf 135802102669463) (lf 135802102669463)) (node (lf 105181121531399715726917660) (lf 860268902083624972) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70926889492573) (lf 828755793682972680) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698373275) (lf 107214061273134) (lf 8560235114981610897478) (lf 14698373275)) (node (lf 68723839311925) (lf 138546787221544) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 108858027065380) (lf 15906676933) (lf 15906676933)) (node (lf 17249018081) (lf 76969840771084) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3522875) (lf 8560181044298291658772) (lf 1597587)) (node (lf 30239724199943) (lf 1134986279256686608) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468941) (lf 7896026217641687826484) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 3178861) (lf 7231925408891845099558) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 1008889885857775640) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 8855419057754612645974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 747674506507681800) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626117) (lf 927848735823216664) (lf 8707746009480191049784) (lf 99516339626117)) (node (lf 66524279136281) (lf 8265105201110486532124) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 945832893937762316) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 882806686598234120) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 1116999922186387510) (lf 9003056064037875679324) (lf 121506840682637)) (node (lf 11806492703664705601568) (lf 105564793733166) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076870068535266164902) (lf 134148203995172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 8560117989505461846028) (lf 3178765) (lf 3178765)))) (node (node (node (lf 107762072780933) (lf 3260743) (lf 1062940778772611108) (lf 107762072780933)) (node (lf 57727112241189) (lf 8264843990133075312664) (lf 57727112241189) (lf 57727112241189)) (node (lf 16107962574) (lf 7084387493895012302902) (lf 16107962574) (lf 16107962574)) (node (lf 1974509) (lf 1098986074036666436) (lf 1974509) (lf 1974509))) (node (node (lf 13892968591) (lf 3277173) (lf 8560280133385698639910) (lf 13892968591)) (node (lf 64324987412501) (lf 9150666008041444212760) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 105013292728328) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121032761) (lf 801722100888010760) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 990900775847247932) (lf 12282159239)) (node (lf 136901614297241) (lf 14362001448) (lf 136901614297241) (lf 136901614297241)) (node (lf 106994141370981130044981282) (lf 1004396185324437524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 909407) (lf 891820483057057800) (lf 909407) (lf 909407))) (node (node (lf 86441664369572614215221262) (lf 138546787221571) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369543813) (lf 138550545711156) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 1044957720237375526) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 9002893890470824935436) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79790579942186610048679940) (lf 3277139) (lf 990893079265738788) (lf 79790579942186610048679940)) (node (lf 837765199679471754) (lf 98966247473176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16309248211) (lf 1080969471202000960) (lf 16309248211) (lf 16309248211)) (node (lf 16577880243) (lf 990902975072010314) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 3506557) (lf 1044932977064640562) (lf 5570207763)) (node (lf 134702591025301) (lf 102265050841116) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029609626) (lf 108858027065352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 107756703219720) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165338640532) (lf 13087801408) (lf 8707755023276515573828) (lf 101165338640532)) (node (lf 102816351084699) (lf 1008906378532012072) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1062930883168428052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 1044950569250865160) (lf 2105473) (lf 2105473))) (node (node (lf 4362346525) (lf 1135030264486920288) (lf 4362346525) (lf 4362346525)) (node (lf 4765294601) (lf 123158187999296) (lf 4765294601) (lf 4765294601)) (node (lf 1941613) (lf 122607492366386) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 747678904554389524) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 891794094777925652) (lf 1138821)) (node (lf 352291) (lf 9664299024) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 131956025983066) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449927727) (lf 107758515421244) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474236461066) (lf 3408225) (lf 1062960569982205988) (lf 9887797112474236461066)) (node (lf 16174817425) (lf 7896026202248525037592) (lf 16174817425) (lf 16174817425)) (node (lf 5839151175) (lf 1080987063388209228) (lf 5839151175) (lf 5839151175)) (node (lf 139104933028021) (lf 1062972122370768988) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86321931657363) (lf 878287699444989976) (lf 9003056040948131495986) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 864776895462899740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 860278797688422412) (lf 16980353243) (lf 16980353243)) (node (lf 68727329235005) (lf 1044928579017981960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537319477261) (lf 878304193998700596) (lf 9003056051943247773766) (lf 33537319477261)) (node (lf 532543) (lf 1135024762163740712) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 115461539381284) (lf 7047274567) (lf 7047274567)) (node (lf 17248821441) (lf 1044912086343516172) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8560235087493820203028) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8265105194513416765456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339913230) (lf 864790089602433076) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 1004413780731969604) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723147) (lf 3342701) (lf 8560118003799113007142) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 8265069170114444247064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 991319) (lf 9150593984532266614870) (lf 991319) (lf 991319)) (node (lf 16712130791) (lf 76969840574472) (lf 16712130791) (lf 16712130791))) (node (node (lf 6641530511650192507012) (lf 1008895936929988632) (lf 8707773031077955321912) (lf 6641530511650192507012)) (node (lf 31339638497305) (lf 8855419025868775440412) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827023) (lf 1044957718492545036) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975724) (lf 990893079265738760) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489084564) (lf 1116994973108994106) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 136351119769646) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 860288695038050342) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 909804095509331980) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 1044928579017981988) (lf 4765048839)) (node (lf 31338833158153) (lf 810731499300388888) (lf 31338833158153) (lf 31338833158153)) (node (lf 131956429406352) (lf 8265006138411358617658) (lf 131956429406352) (lf 131956429406352)) (node (lf 1990771) (lf 1004413780866187334) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 3375481) (lf 828755793951522858) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 837755296490520604) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 14965571592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 891794094777597960) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 1335336) (lf 1062960569982206012) (lf 1253401)) (node (lf 136902151184537) (lf 16643981352) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876163) (lf 882786897200971796) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 1062957271447273480) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1117005970372755534) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 117659958689846) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266891) (lf 860288695306485802) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 8707754992490189996044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033517067) (lf 3539287) (lf 107756703416356) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 10201169944) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482323) (lf 8265105220901695832128) (lf 16443482323) (lf 16443482323)) (node (lf 2007157) (lf 1062960569982378058) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 3408255) (lf 8117450195821876772914) (lf 10403094675)) (node (lf 134152768102548) (lf 117658213859356) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725987057755) (lf 115461539381256) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 127550328438792) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 13826023502) (lf 8560199085085080240196) (lf 3959660571)) (node (lf 855786745484361882) (lf 1135009369000722472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258181) (lf 105014769303588) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 1062970465587003400) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830169) (lf 83572547584016) (lf 6509830169) (lf 6509830169)) (node (lf 860229) (lf 13825065036) (lf 860229) (lf 860229)) (node (lf 13429788193594314408012) (lf 1004423675128807474) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424553) (lf 891794094777729044) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1044916484390223892) (lf 1138823)) (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 136354475212896) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194319) (lf 120952655151164) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720901) (lf 3539297) (lf 1062970465587003428) (lf 86321394720901)) (node (lf 131954281660560) (lf 9297996766251510611992) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038389123694614) (lf 1135043453861691468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461493) (lf 1062977070374420584) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312403) (lf 878300893584719896) (lf 945857082320977976) (lf 10537312403)) (node (lf 31339772813353) (lf 963856087936237596) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 76972189777932) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 882803388063301640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 1135014320561684532) (lf 8707854105766852788298) (lf 51131384569869)) (node (lf 1581247) (lf 1080987063388209192) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 122610311200804) (lf 16577798375) (lf 16577798375)) (node (lf 3227907) (lf 747674507984289804) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 765703198936973348) (lf 2483134469)) (node (lf 127005875298439) (lf 8855419019271705673744) (lf 127005875298439) (lf 127005875298439)) (node (lf 16040714439) (lf 9298023803242437673012) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 990899676537126980) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 3441009) (lf 1044926379994873894) (lf 9731956875)) (node (lf 33538930286643) (lf 9298122867041077215256) (lf 33538930286643) (lf 33538930286643)) (node (lf 794649) (lf 9298167939321234718810) (lf 794649) (lf 794649)) (node (lf 16577880247) (lf 945832893064773640) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659591) (lf 1116999920173121560) (lf 891820483057057852) (lf 5838659591)) (node (lf 66524816023593) (lf 9298275991627431346204) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304993) (lf 1098955282677751820) (lf 15101304993) (lf 15101304993)) (node (lf 1153060609204256988) (lf 107756703416328) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270363) (lf 113262784528460) (lf 270363) (lf 270363)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 1004410480183771174) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 1062926485121630220) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 891810587452260388) (lf 11208417415)) (node (lf 10920940896786378440712) (lf 927825091356852248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 63228026183699) (lf 1135009369000869946) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896947) (lf 1044943978019749958) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971768328) (lf 3473785) (lf 8560172049193664806954) (lf 1224996691971768328)) (node (lf 64325524299813) (lf 981870486713860124) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139083) (lf 122606955347976) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 1044916484389896200) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3825410069) (lf 123158389325864) (lf 1062970465587003452) (lf 3825410069)) (node (lf 1116994424628740248) (lf 98961147199528) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892547) (lf 909808494965243924) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 1044943972181000200) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 1117010368419266646) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 138550679928886) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726091) (lf 1004411579963850794) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 8707773006888699510796) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13624254603) (lf 3359067) (lf 129749620326436) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 123155503644696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443400341) (lf 963883575726948428) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250681444) (lf 990907373118521426) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161207443) (lf 3539327) (lf 7748524321546269409330) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 136349911810076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 127556167467016) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 801731996492808200) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 15033720928) (lf 8707809066472044118084) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 1080969471201902632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 122607492284452) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 666609713080860684) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805813401) (lf 702640709391581200) (lf 10805813401) (lf 10805813401)) (node (lf 1663051) (lf 16107044940) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1098983324385181746) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244331) (lf 747678906030800916) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 7453367392674450538516) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 8264952072126085890064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551710733) (lf 138555109113976) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 129749620613180) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771571798154) (lf 3309923) (lf 1099008059235991588) (lf 85771571798154)) (node (lf 32439284441139) (lf 9150449835259330035736) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951430) (lf 9298122896727891165262) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 1099008059235991647) (lf 2023543) (lf 2023543))) (node (node (lf 10537345173) (lf 878304192119652376) (lf 7305793459875714990136) (lf 10537345173)) (node (lf 35737953558553) (lf 1134992876326453276) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 891789698409218060) (lf 1826911) (lf 1826911)) (node (lf 139105067245805) (lf 1044932977064558600) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 963877534855512118) (lf 8560280157574954451026) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 1135043453861691432) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 129755190755364) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 9002812825677532119052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 882796790993436708) (lf 4630814725)) (node (lf 1035927981061849222) (lf 7084252369413516525592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079631) (lf 8265105214304626065460) (lf 16175079631) (lf 16175079631)) (node (lf 16175177961) (lf 1044957722250641476) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222795) (lf 3539313) (lf 7453367402570055188518) (lf 11745222795)) (node (lf 33538661834773) (lf 9298140881439586730008) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 14965792804) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 1098955282677071880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282175639) (lf 13087506460) (lf 1044942872669356092) (lf 12282175639)) (node (lf 101717107974297) (lf 12482723880) (lf 101717107974297) (lf 101717107974297)) (node (lf 942181) (lf 860278798225293332) (lf 942181) (lf 942181)) (node (lf 1056863) (lf 120952453562376) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 123158389325900) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 119858847760436) (lf 1663171) (lf 1663171)) (node (lf 131957033582820) (lf 990896932522786854) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293461) (lf 7748515293456293724172) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 1044932977064558628) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 1080947480969150488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 927847081589702720) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846332147) (lf 1062972120894373958) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187981) (lf 3375485) (lf 9002839868166017318962) (lf 1187981)) (node (lf 93091568025198314593337364) (lf 1134992876326158364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407790235) (lf 107764957872136) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410315186360) (lf 93461307228168) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715631349909) (lf 12080144436) (lf 1099008059235991612) (lf 101715631349909)) (node (lf 33539064487979) (lf 1008905279020367912) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 990873288258060308) (lf 1925283) (lf 1925283)) (node (lf 2023647) (lf 990902974870536200) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 1135026965952036954) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 136351925076026) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 1004423674591936554) (lf 16846250187) (lf 16846250187)) (node (lf 3195173) (lf 8707854071681992327180) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624369291) (lf 3539291) (lf 990899676335603748) (lf 13624369291)) (node (lf 11745452175) (lf 6715425574329711493144) (lf 11745452175) (lf 11745452175)) (node (lf 16443285653) (lf 1008923970718318668) (lf 16443285653) (lf 16443285653)) (node (lf 13724936101522781798452) (lf 1062964968028889170) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7748434236364146507923) (lf 878297594512916496) (lf 7748542335944778924082) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8043591149838238384156) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718491165) (lf 129757338238984) (lf 68725718491165) (lf 68725718491165)) (node (lf 9298289549712696230074) (lf 990883183660941320) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 16644333688) (lf 9003056050843736145988) (lf 12550627475)) (node (lf 33539064504349) (lf 117653516156968) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906709733) (lf 107764957872164) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 8559955859918876213260) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805780625) (lf 864770297587630096) (lf 10805780625) (lf 10805780625)) (node (lf 99739700883462732043010058) (lf 123159127523406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554573168874) (lf 882806688410271800) (lf 138554573168874) (lf 138554573168874)) (node (lf 3359023) (lf 7305712375291212873748) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p31738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d42fb856687c3016c2d283e0a56f085c37986ed0565030e06180bf00514ad61cd86b3027e0c32959c5150a714ac60c280b703c14abe2bf85c0a55b07a444b81990fa320dc3e852ab8de60dc2131c26306e14aa630a86130acd4a9e1cd813f0611234e46a88d2a54b4a949538a5306422942953c339064e2d92952c33b064a0cdc54652a39e823aec0c88ed69dab4a8c76a8195032e3a8a76aced503223ae2951cecb1d5e064c79f4fd984fa09a25b4c417084a3f6254fcb69153d4a861e083bb090d2f7e57b8beb06f62f7a624c52904061e0429c437387320dca5bcc2030a711ff641487fc96d32de419a831f16d12de65bc832318914a7e77d8ec303223a9a54fca9314c20c7454f529d8b46167c3b242a584220a9294dc6f306e5489e3bf9226a5331e0c1d747a591161e9294bc1ff02d14a56109859b0475472e1cb8201075d1ffe8e587fea52702a413d437587320dd2948c3990de60dd2947c17b036146ce2f1808104d93f7e3b486730e2d3f5e03585cb011630a66148fc09f8b188430e85669f83083c035825e986b30d47e28fc1082e3f7a7e2cc351fae10547e24fd7883630d27e9c433082530d67eb8fd308423ef2614c7f30f4d2a2e8d98a8b186a309419c8c28986b0c7c1938c34951746cc5458a7f06422a02946c7550e961b7a945c76b0e2d4a260a084a2a2f7107420c917aa50f00e41e252858392074c0b15283841e01bc12f43c58aea0f1241fc88b107d4a060e481d302d149fe073803b05b647d493ed1ed02111efe44587be90cf15ec105886710c222c446d87e31186087c19d867c8f8320a43e0527b8842108c75e52798aa6155437f52778a96153437f51b98b4a46e293ac57f0b364902939c75b0eae1d54119831103b60a1a938c3970f1e08241d7526f8f061cca936c76f074949ae29087770a6549a62b980312419499e2b9870d0be149962bb85cb041e01ac908825d24c71fcc3ee5261a4821df43b2525f877a14bc29683e0a4bb1b3c36b8764a4b705540845259850e01ec063840ea4af01bc12e480991b62022856cbf50bd23062832d065049e092481f5065a15a09148325255a4aa15ec2bb9180a4ab420c2b9908482d7159c34185f882cf059c0e5816aa4a703f423542f987260be2917c38f245d08f6109805b050a08f2928c2fd2371493e03b840ca49b05f40bc840ca49714b4301802902ee0782924c8ed0ffd491e44788e30f9149161009243828205a2920c6ef0dda159a051c4f117e5027e04f800f014548fe109823ca47b01dc20751b9842646e291dc5810daa16f291cc17109a148de306862ea46b1834112827aa46701dc20844678dea119c27252318a4207d491785331066224e44a8892a45f07d41d4522d87260894306827b03860bea915c6eb02ea0d8a914c3990df6489e3098764a44b14a428b8538a44714ac1cc86fd0ec90f2602283c8a4431a3439841b58cda03f415741b3836607240da52138a8e484c2f8521f8ae2087a90ec0df01391b8637987648dbb1b843a686dca4371dfc396521991521f8290bc2530575485638584270be1484e45388db1131086e105821aa423082c01b8220a41f17242f6520d8416482e16b8220a4130ecc1e252078b9617b2902c83b11532334454520385ae4806386867e8f371e6c463867ea3ff1af40a5830ca3fb16c42f6484b9096236c41c51fb9096236c3ee421d8072083c2be821ca3f315e401e83c4a3ef039c08551f58af60b6c11051f38d7a052c25151f18772194c073845ea3df042c8f6c7e30f7b22c43de51eb8bda10a406591e98c4e112a8f3c6cb0da21d928f2c0430791478e37884e4a3b70efc8ed45f38b360c0c02b823e8bdf17cc29e85eea3c3477c0af812ea3bf47540f0815d025d47762e4841b0be1476e2f18081081d476637d8370a3af01d413e826aa3ab03bc07681e0a3a7127435f51d18776161c1e451cf877610c41e4854b081d1cde297862308791cd639a874b0e6d44ae10b82e5225547363a4862f11d6472e47688b29087236c42547938f26210a3f9c8db0fe5001600280010b9609728e4c14103c122963cd88668f2b1e5445251c78b06214a422c7951089471642788cd10c91e7e3cf87faa387212c46d88a6a3831dac317485387760f223fac64b0b7d1e7e3cf88528fd71fac46e87f48fd3236c3f4480b90161fde46687f6a37f22443dac8bb0f69180e0a28149005117fe301854b0bfd051e0a38143005146f609e813b005146ee05480d4a373016c11f43a7871e0e9a8dbc2e101e20aba8dad1b5065a0c541948b68a36b46d4624831716f146d618d833116c946ce8d991b506660c6c54651b5a366312418c8a9ea3670cb418a832b152544ae0788663055d448e0e581d3036144868909123083244aa890c41d084644828d8caa9192212b464151af83ee04fc0b4512f82f205f42085127a24e44bc2129120a24f107c20c9126a273109489c51ad82f605e48d651ab839a07540d84fb39f663edc21191569f6710942108fb28577082c10e42b7856e0aec8d550519f363e1c1628fb885770aec83c82b921d10ade82882cd056e0b2483042bb85760b4482951aba0a246aa8d6c0f1005215841585051a35a0b0416b9050a35b41b415e90dea357418c86e82c522393dde8d591ad005a00c47bb51ada3563b0401b8ea2a35700bc01a803b1d49) (ReplayFast.packedGroup 6 0x184421646678cce1d929a0c61104f14cfe0fd928ea67b44bc21e533b8de2142c39952f18f024bc299cc781153d4cde054860d244d4c261c4930881a74acc06953358eba0a1a999c4fd26631db4299532f87124c6a996c6e706c94cae2ec8268a39314b48e453298ede4c9e1d387190237231c416410f8236043c014532580c20352991c11f02cd496e0fa925aa623070498853218dd60fe4268531f828e0c3a98ec0b5085d4c6e0f384fd24b54c6637e84e8a62f11842745315815610bc1f6862ea627010404d5311874e4bb4069530fa5be18b297ec5e90ed613fc0b886e507f21c6497e84d08fa31f44474528783364a1c069530d839a076c0b1530b827e0c3a984c76f074d4c1e0be84e6a60b182c21653038b4a0f7a980c17109ee4bfe37284d0a5fb20a447352fba5964be690c85f0a5ef1f0443a52f5830e1bf427346318eba1292315c6310e7a18aa979c1e725dd4bc61048a9ea5df1de41d352ed8f6e20ca28cc51925b14bae3bd83a6a4b71dec92d52e982ce04fc1a952e78f6a0352972c8b90c5d4b8e37884e6a5c3182c1e6842ea5bf20d445f52dd840e14e296dc207153d4b660fe85388f8b1f1441952d78a2e06b296ac5b125a7182c31752d18a66224c45e52c78f720352959c8570f614ac6308827aa52703543dc862ea50f1ed43e6527f914a20f293ac6e5099d49b60ed8168911f231c447525ba4ae0e9a92cc3a524af20cc4498532a4731ff43ec52318afe16f2913c0d30c5a1ee63dc88bea44307dc963521f8dca235290ac0ab01a9209e4138896a41b03f433682b0a4071c5c2b987189fa70efc7e9416b8b0a05aa433c2d110cd47d61df9258a3af00bc92d51bb8af6480a8d6c573242945ee1c792309fb3085c8d64a9f8a524aca47bc52b2561098e1ce826291eb107c8bd48f3884a4a1a478c6ef244d23be1098fd891db0e5494948eba54a2a7a471c21324e923861c7926c91bb082c93f43c587660f1246dc5d124ad23562919238919b00ec8fa48bb8af6483244ac20b243d222e3be922090fb08548eb4219841608621d4c38f075109e61ca827884bf083c12f425d841e0972202c3b7080920de0f891ba8a67148429942fb87260bea117c20d045d08b6106822c84f70e5413d4401876e100217bc39305ed09de1ca8276843f082c10f422184160882153c211054d0e961c783a487470e3c1d143a1871e0e8222ec3b908b90f461da83d088b30ee422c445b8772116a266c5230999134629184d0885b149c21644cb8a46132a3e9c8370fa520d641b8834904f20dc413481d906e2072403c837100d1ee641b87b8838f22540e347cf912a1f3a42ec89510b920a644a887c8f6f22543db47c5912a1f12005c82900151f9e41487e68f5f20a43d7480d905220323cec88b0f39221e44588868f5b222c3d64869911621a2028c8bb00a122e645d88b890b722ec42d48039176200a3f8c8bb0fe1196e46a865a90232354408486d91aa21b2463c8e311c121e647188789043238c410489b91da226a3d0c8ed0f4121de476887690af23b442b481f91da207a409c8ed102522c645888c6910b22c44424873916221ca441c8cd1105213e466884e8f5323343d4487191ba21c23edc8db0fb51e4646d879090c3236c430474991e61d22460c8f70e9122864778748913f23d43a4489d91e21d2244dc8eb0e91196e460865a8a8f22742a348999136151a3edc8990a8d1f6645085468faf227c2a341c78fb2071a3e9c7db038d1e8e3eb81c68f431f4c0e340518f460142005c7a100151e763ce800a8f331e6400547978f2e002a3c8c79100151f260f485210a66223c47187c902de066447086e70e2e2234476881f058e0d8a905c20b0ae6482a1b1c39106c50d961c88364899f148c26744978a4a125a215c527085510be293842e87ff0edc1ff4403876e100a1fec3b707f9117e1dc845ea57f085495f52ab87324aaa8f1c52b23c54a661cb929896f314a45bc52898a5a4a2294dc39925354b3e1a491caa4a3169492852cd83e649aa917c77b245d4a0e2e89282a49b0efc926524f877e493a929c66d24a548ce1df9232a3f30ecc8fc52cb8aee4842912c1fd244948ae1c8922aa47b0efc91e43c987760f228f2c3bb23c9119e2958466a3b30e648ec4287873a0a1a21ec52f0879099e10a826684d708541354269842a09a2270c52b09c1104e1df8412881b0efc206440b877e102a8dbc217236d0c2e1cd830a861f0e6c187431187360c421bbc39906ed0dc61cc837086df0e641b7423f842608fa11dc21304750906109824084db085413642ab842e0aaa157c217055d11ae1e0846a8473084c11c43df877a0f7a253c52d094d129629684a4894714b4251430987360c22186c39b06190ace10b82b2855b085c15642b1842e0ac2137c21504dd0f761de83dc87b30ef41ec43db877a0f6a207c3bf081d10461df8410893f14b424f44a18a5a12821d7c397075d14e6294853889d314ac27444e58a561392271c52b09c5139e29584e6a25f0efc89743e1877a0f8295ac347256946ce10a91b2a3e714b48f941b5842e06d28ffc39b23fd4b2602191c68be7084c2f947c391aa1f0a963c11f02c508f62d2823c8fab1f540e352c58aaa1a723f7c8d50fdd4b0e0a08162902f235440b52c182f606aa95fc27f00f209aa95ed2490fd94aee3df88c8a573)) (q (ReplayFast.packedGroup 6 0x8843f188b10fca1efc0808399072e19bc38482ed1b5636f48fb93e30cfd0e369eb8d3f071a0b9c6e687091ada0a646e18571056a1d4c58a93ef04352c5614c8dc31ada094c6684753a7ae0b9c3618dcc871b35b414c8dc3072e36bc1288b4085330a649f08d6d007604049eb82b5071a14fc2be857b1b663734611810b0f76218423c8b150d321d4a58ac1cf03ae06ba3a9cdbf0ea6073c1cb8b1508e614e46de8b1109de117a611cd6d071a15ec6e6857d1b660a649f689b5832a36c21c6cd6d053200ec9eb82b504421f946dc8dcd27fe02b63df93d7056a35b401d93e1021604240f1820b19820e641c6839b073a0e5c349869918ea26d46298c4b18464e2c0b781331036071c05880ad0f394ffe6b693d7056a0a6401d82210fca1efc9f08399072e042c6d893e387062f626dccd6d27ae0ad414c803b04421f8c45887e50f7e4f841cd83970e1236e45e547098caa1c246d653e181ce03946de8dab1b5936e69eb82b50cfa35b401d81091b720c9c6d74db99ada00ec9eb82b507360e5c33e81090d82053c1ac4dab87320e6c610c0fd0cda0aca403c5d70bf11c261cc839b0c9e194c15980fd1b790a6614c8d3e85eb190414942999ada4f5c15a839907360a646d682e105ca03c46d78dcd056615ec32782f50e121e6e11087e311621b1433e47099ada00ac01f94171b650bd614c8dad07320e6c07882b30c9e35b49eb82e51b9a15ec1708db1056a372438682f50e071e6c3f142f59ada37342bd93d7056a501c10d42999b6235b49eb82b519820e641c6839b073a0e5c9f08dc90aee5044687803725964f8c3ee87e10fe622a46dc85f127fe17b493387030e1236ac3138dcd05320b9c0658daf2806311c61082f5100d36e62e58db91b555046a088db0a83722a42f553e1a7c236c2a0cd3fb0119505e2bf8852a82b0004001825f10160a9aa09c7010bf14f861cc839717b250349f054039ada4f5c15a8577259636e43f287e10f5a22a49f18093070617c29f1c427280636fa460c39d072e4f8a403c60d04ee201c460541187320e5c5ec93e127f30e641ce93f8a81f0e741cb80df052150361cc839d2655502e190831f2813042495d867ca80f36c46d78dcd0eb61d4c1cd8761072e3724397870d18960c9436d8c74a80b198c1565403884a11ec6d9540180d602426dcc399073a171c2e4826f010236e29ffc35f27fb172c7e053fb8f521f829fcc07504cd47b608491ed11294fde01d810923da087a9fac59907bd4fce32c80eb08b94fc60ab8108a7df19f49ecc8b10fc54f5e6b693d707364f645d953ed88f236fa9f0c35f1b554f7632a867ca7b30e6c1cb93e106a235b49ee86c127b207741cc81cf19a2058c018937f1b5a0fd46e186d51b9a4fae2bd865527d319f446593e78fce08829f0d3dd0ea61d8436d8daf1ada4f841278cd0a7c7192c14c53e19b5e4f849ec839727be1d4c0e793e316be4f9623e8538a7c74f749ec811f0d1a11f45668b6309fa36fa9f0d3d9072e36bc9ef81dd039e05929efd3df063a0c8c54053df949e0c7c5aa53dda7b20e6c1cb8bc506a636bc190832516a94f6e3a987610db14f5e9eb8dad07360e5c15c82c51b5e37341a986d519a20fd46e153d9a7ae36b46b682bd1b614f5e1cc839b055a4dfc3318d3f1b9a0b6c6b653d58c1a18b29e9c38711c14f461c886e71135199e33586668e331b9c38c53cf807608629e6c58923c94f2e10181410a721d342525343816a4d0a9bbd3770e254f2644988290a6606dc26853c7830e1bf427253c58efa1a3436d53c38f0e1b6a05bc0b7017200a29e0c517277f1e1c96c53bda5da0ea29ddc16f27731b9c1b153b78d760c429dac76d09de14ca447c7e70fb11c76447871ca767182c31653b191721f329d7d0ad18294e2e19381330d4e0bea657d38b088d2b0e6578ac3095e2aca657c4b1097632ba9d6cc17097629da9d5d3ab182613c457c53ab89de13f457853a98b5a2e7a969c5af25a52ad625b8ab4a74f052c25353a589de292a55ac4b509522ad28cbc177035545b661a88f522da10948cb53a3897246c207bc0fb01ee07829d0c5e9183d4e7e53e85e914f14e76230849ea7374e6c27c84fd14814e6e55584fb14954e6621e8446a72f04ac0d543a583da0e1c3b7832b07494e561cc817b03c14dce09c9372a7270d94410882ca723176413552eb83ea4baa9c7c17b25354afe0ea92bf06e94e360f2876b01124cda2e1c5c30a9217129c5c3df08794e2609c86ab038e206c17c53878226048c014538588c2128a999c1e926654e0e3728718a7034e0459884ff19214e0627e84f9163904d609a81c6a4570a7c915537f81e20aaa9bec81f24554dee0a584a4a6f30504252481d903a23029bbc88f0a654dd60e180d4a6e71aac17c5371803204ba9b7c7d310bd4db63e8819a8f9313f43e4536b88c247ca249c82902e21b940e38493099d4da67a190b9048a41da9b3c13f02c94d9623f8734a6c705f428681b0a6c31e0496d535f81a610b29aec8b90c554d6e0f5805f01a94d661d3819b26af1f3c41953378bd24cda9aac09724954cb60b7932ca6a705dc0bc8028a65b0e0c996535182fa06c23dcc5b100c618ac3dc80d690b321e442c534f8b62018c949534d83ee047c94281aaa69705dc08b81aea6931d343aa8732915f1ebc45753478d6a1d929a2c3f92687) (ReplayFast.packedGroup 6 0xe641cd8d7f1b4a198c15982ad05ca038c6c78d39007a15bc2ba853f0a8202b410683990736198c66f82b3055a006415a8d991a16367c6bc94251ade4fc43dd886108ba117c24684bf198236240378791009e4fd46c24067853a02b4033857d0af635b472382b505c60b946fe8d4d048600ec62393cf0fca1efc9f8406780ce36e244ac011003e02723d2c017013919460c5809e845b004400f809a82a7482490285ec82a346ec9ec920a80cf08b403380df1a0d019e05688950486032c0a9803f045a0b3c10f87e50fc61efc3d288b100ce23040a880ad007e032c12182cf043e1f943d280670f7e1942623c0e31d051946167803f1b560e641cd8cef1a02039c331810b1b620aca0a8cdab07320e6c1cb8cef01ce194c8fb81090cfa19fc0a88327067219441c18c468ca319bc6d5829d07320e6c1cb83270672311c0b7848909d6066c3e3881f06c64eec328867e918302b401f8243059e087c3f287bf1b56349407393f0912b054c01f822d112a36ac46080df1a4a341c689920119be34d2a16c52508b9480616d942d043d230605682451182331a66fc39907364802460c0ad048a337c16d88c0a403198c17182ac99bf0e6c1cb8cdb1a0233dc36a82e306a523060568245007e36ac110942d19dd054e11688951b560a740568e3b1c62353401d92011182054ca16821f048a337aa16c65301ce50ae3ee87e50fc621843df88b108ba0424259867c82a7032c14e9201007602b46b68e4705c637f4121821f0fca1e9466f80678096054c0335201856a0b6c6b64e998ca64802116c8951b5602b41cc839b22564f7c9bf864f0ab60ad41708e991c7634647188e471bfa383495283b90486374410d87dd0fca1f8c3f087a5116222a466f8031045a3834723839d072e0a5c313864128563902116c0ad00961fa41cc839b0196019c116942d063e0ce45e4837d0cf150b6056820d07320e6c1cb8bcb17b2096e114825b0fb508b6056839d072e08b418f8ba6a8571c342e585ea9d330e6c1cc937f05c20ad401f8e9911961f9ca15821ea80f15342ad8600a54b0e641ce94069d330e6c1cc937f056a4f7c2a6864f0aaa44ac952867d0fea3a62a15c0ad0486091466d54298bd2489a952c39b07324dfc17093df0a9a155436085c11c120e6c1cb81252549509e32585ba912b0fbc44a4db1831634fe008801f01be026a44ac29d07320e6c44a82b526fe35b416d8d4c912b36ac71883b91a3202b42c88247041a0e641cd839d1a7e0aac9bf82ad01c6007c6a6864f0ab600ec13788951ba21f7443087db08be172c2e884bf1c8233047154d3f815a091c10d8d191a7e36c4720542587320e742ec94069a7f02b412385910fbe1e543f188b11a3250942da862701be34faa12c1dd039e0e6c1cb94251c8e0b941718161254a37f2a12cdab1c62194c8dd8e0ca35b172c8d654158982100a90cd2190bd934fe1ce8397052d33961af94148e131c2c38440ad815a34fc67254238ab609ba741c0e707320e6c6d582b30cc63a0a6bac0e501ce35d46d58d8ea7db01ac0368dd127da38aa91cc5d124724a0a043c0870f21508619383391795370e6e185710ade35fa6e1ce3b0afa3662672cdc319ca02b23d1c8170f45507e3238292a83b154c2fc54178a92154c2fe54118f2a16d29efc399073603c41594b53a7be2d4aa07c55b0d39395e1cc839b073a08e400c82b30aaa08ea6b6c3990736391ca028de899cb35b46728e3b1cae0f9c67b540780ea09ba712c06b011933967128cdf1ada0f946724e259ada0fb41f98e24a7db0e641ce93a38bc602041374dc3815a370c1ce839b0a9208ea551d3ed18fe4e8c5515403801a214a9ffc7bf02154fbe2e88400a7db12348d884ab09662a9a9f1c553081d370e0568dc310a54f8625c8ca4a7af12b465a53578ef613b48bd51ed8a4e02d40e34dcd8d261b626e4c0e5058647b26e1c39b073a003411c4db38f3a1f926b6c39b073a169402d82409a7f0e6c1ce92949983175c91947098aee088490c91dc815b33046d980ad1a7e1c246e18d0f8b060f22384cd6d0ae2343c3f188b1198236cc0568d3f27ae0ad423f8dcd0e120a62687cd6d281e343c0568d3f198236cc9eb82b5259637246dfc587079136f600b809a9b730e741cb82909b630e741cb864701be0a5a6d7d20927ce21026d6d35703313346325844699830fc46684c5380da312e3f287ad0121308e21891da936b01bc2e88402871b01b404840ada7c226d43f188b127ae0ad46b6803b0fca1efc0858c23015a0e346e640ad815a4f5c15a87090cfe0e246d8438d9ada00ec9f093d7056a0e346df89b50fca1efc084810b0fba202405681571b5e0b8c6d88dad06f60a9c32c846f1b79308e6b6838d1b7e15f42bd8db308f237324dacd6d041623344da8dcc871b35b41058c231b9a23346b693e100764f5c15a838c98474f846b6803b27ae0ad44da838d871a1f924daccd11ada00ec08093d7056a07740e7839b072e26d42b88dc3279e093c6d786d502c60d6258ac6410bfd26d66b693d7056a08821c6c7bf07191d4e93e8220815b02b46d8438d936a042a14cc6c30cf902b61cc839717b235b414c8dc30ae24f5c15a838d007608843f287bf27c2042c3a98dcd1ada0a646e1857127ae0ad41c6803b04421f941c180ac8ea735b414c8dc30ae24f5c15a838d0076))) (q (q (ReplayFast.packedGroup 6 0xc0417e92391d863b1412383691dae165492e87650c9217123fbc57b0ca612fc22f886b0fce1fda354c04500a2039c6c286a9008a039c2bd8653078e00ac110857b0fc622c433f8701079e180476c43cfa3763b2a028cd850ca60f1c022802b0aa601440738ec10af60f3c3f188b10d5219f436086c30b823b5a1e7c57b0fed02c61238ed70b8216fc31d925c80a336140288653008a00ac00680b11d823b44105857b00da0f3c3ee87f784421aa616b8eca879f154c2e383b910c21f6c3c8845d091a0f3c9e740b181623612074c6470bfd02c605880e90d521fdc3f388cc8fef1aa42bd82db0ca621ac465845d0cfa12cc46e46a98aa6194c015854710d61f04351d3a71dc9183e036841d2829151e00687fb08b903a6105820f1de2176476f40b1805615cc6d280b104163b92058c5730b8e194c1dc80e901621f6a074c02b0ae636943ee88cd1dc902c601585731b4a01442a98653001a0ee4421886108ba12341ef80b10f220f3c7748f530ae623343f287e10f5a50ca058c06d1e750146022802b0bae01447608ef10ae63694772405181620a740068011005601141e394310bc6175c2e386530772082c2bd80510442039c07487dd0fc633246628ed91d8a1fcc3ed88b1237649947e0867f0cfa183c37387690d462284115c82106c502c6022854700a203ac0738ec680a315ec0068011005601141e394310ca6175c2f182210fc622c433e867f0ed2082c2e383b90fba1f6c430855308be1174291848d0dca0f7c3fb8051091e3c32028c6a9041601ac9328791072a183c09b80b104560f3c02887488fef3c447ac806b079e1e422a3c00d002200ac02283c72862178c2eb85530b8e194c1dc8ec11de23b7c77080e70ae6083c03587f704ba09c43fd845d10d62294406800b0a8e0a9411582f104823b723fdc48d091e50d23fbc5530b8e0ee43fd87f710d21e7444c845d091a0f3ca1a5431a86250dea1b82c5058e3b02a1bcec705b63b82a18c2b50bc6175c2ad85530ca60ee415882af06ba0e64a188ec11de23b7c07382d3041e01ac9fe8ee30ff60bf4434879d1dba1174027848d286b0f7c77454318bc6177c2ed85d70aa6171c10582db0af60b446658ed91d8a3b249fe82fd0fee3b0c44c859128623b5a6c2c04500563b6c77980e71b0a3dd42bb94389b0b36147b28ef3008a3b6c073802b001e175c20884bf286a218422f853f287150d677980451db6039c0159435287936160228edb01ce3bcc015800d286e50ec7b98d85287b1eec08581911e8950c692e85c09b0b01b410580e7077221843c89431287a14fc6c2543d81ce50e2a1dc0e70ae250e68f58f44a86f3bcc0228edb286b0b547a24d8588ba12342478d84a86722a46d854318b361664782804f1eb550be2cc83dca84b156c13653ffa3de4b2a9f8d1f708be21843dd53cf87be3b3a625c57b05ae312c11053a785b206448fb52a58de2138293ec5d90bf9480632385fca3d70b540c891ef04413a0e2eb840e9b73178c2084db18b92107c20091eb1b5701b420f808c880301b42e484009b4b0b6474c819111921efc8fb4d9f85fa08fa6c7c6f30e5d362622083dc9b0b0f7c7ad4401883e10026bec2fd055d35d643587c1021135be93e92ca8d2f1a5c3974d398d7a4e9a69ac54b0a9210c41ee8d25802e103a685c03700623ac2680c0eb057a0a9c680822099ef02b41cd8397048e09141a986d519ed341e93f92089a0320243ee4cef83ce4d6266fc0df013d1f66075865908bd09be20b85c90be108a6056820d07320e7411482270fb21e442e3806904dd311e5da8bb706f62b8a61bc37d176d236641a88d8985b22c445548c183da0ea22f5c835075115063ba83a880cf0e641cd80671a1615046d286630566004400f921c8a83019c685854127f235ba2a0c0671b56363c32985411a16230415a8d7f0bd64f7c69c839907360acc00880e3003e00f40138217188e30dc6cf8cc1097e117c43587c1185930de0338dab1b1e150468588c1056a35fc2f593df1a720e641cd82b30022038c00f8c371d3235f2623cd8f0ca630dc33e86c104b20ecc056820d0eb61d8c6c485d119be151c623858d0b2217949578d9899bf00f43de8c2c988f0ecc056820d107a151c8fc858d0b22105c2b38d990afe367a61bc03d11921efc616c10b031602822f5cdab1b1e194c15a83b30ab615349528d6f0bd6367c61b8c470cfe230c430845f097e48cc6c485d1185930de2f58d9f1b5635d469c855b0a9a363c32982b5076630dc33f8c478e02501a61bc8c300824a946b7875b03ae30b42e88d8900ee330427281a9014130b6056820d0fb616446cc87d78c8217f22f5c55b254a35bc2a685551b56363c32982b5076602b410685cb185a000c6be870d0cfe1f5c46188c5107e1f6c45492090b2617ac20b8d850c4e362406f8431089530b62ad92a51ade172c2a685551b56363c32982b51afa1c3433f87d7118a21a4454845f185a499a460cdab07320e6c155937f055a0044071801f0cc623023ebc3b3015a083445688c90fae17ac33b85910c4e1b042dd8d98985b12fc20b92331b1123066d28d8f1afe34e401e864f1afa0b6461688c1280e367a616c7010cfe232405087bf031647da460c03d07320e5c16c870d1d3230b461b88c906f64ffa3f4c7e9045d150603385410af235fa2a0c0671b56) (ReplayFast.packedGroup 6 0x163c6db83e11c5138766f880091c230fd46714df187de00226b2c0f10561352e0658627089934be00483f519e93276296852b0a5e32a464e83f9190533ee296852f0b22163c65ccdc107c23952625c5d90bf529d60048a751ac2356420e806d189611cc6a8856f0072290442087af1971312e6b0808503a207640d68d5d098214ac6258af099730244625c1971a952ac62b89210952b13043ec4a878cc603c417282b094eb002423f8477010a07440ec852b03620fbc71a8e2f1c723844260819715e10fee395851c8013396c1fd800908fe35940aa8cfa88ab194c54391f687f7396c29784550a562a54697924f1cda33ec1fd8a751d152a565588e6d083a2a52558c6a91d2e109c54ace8b14ea33ea3ccc8a50f310fee00483fb02aa13046b284751cf929d6004847b02aa359222ac455001214a429684b3097231fa22ac009029e1d44294852d0ebe1b648d843fb80121d44294852d0ebe14ac36c83fb27ae32a21fdc5290a5a14ac25993e08013396c1fd8e7d08aa3a7400485e7152a39b462587590ea214a43af852b0db2387423d8e8b0e5a13043858cb9095632da244c5c9083613041fe43fb87f6077c0e8847502c5002674b80091a5e12242c28a7523ca38fa244c4891d162ac472d4489801234bc74b84891c7e36762c391e4891313ac54a8e6d07f614a429583c3082a1224092811f1b3a37c461ccc3b15f613c461c4df19d3a0b146f892bb0901122671f8e9d0a5a14ac6b28489007a47e41e09253108237c43e080e5058e0422004c00908aa396e53a8e3e88ab0fec0ef81d108fe058a004c00908aa3a2a6e3c4192411115670e8e9d152a39b40368c4b0ea21d7c295847b08e238fc73e86d9083200e42bc92091072371c22a8c8b0a5214ac2558c869b8f14bc2968c4b091e396c1f08dc7041a2a5473683b70f22012c67d4e1d87f61eae0ef81d102c5002674e8a951cda01b420e93271c3a35940c980910f561eb43de87e5020a00249814e1da64e2a54736841d1d3a01b49888e3f0af2290442087af0122065c70e5327806a00e46b28e3f26232a54736841d189611d473e84c10ea214a43af852b0db2321c29584ab19154c0e4668d9c952b2a5473e92e58a5a14ac297840d0816007c7a9c55b08d53b1623e872e9b4b14ac29780810bc6104a557c66305612a56625848f2472396a53ac3f119f50fee625852907f612a455343fb87f614a46258a950d5239b453a847d1aca387455786931b3a0b5455fc4a915112abe294852b155e0fe47a94aaf8a5214bc5574a7598961d44294875f0a5e29d254ac3fb1d2e2a5471f8ab188f611e42368d651d3a39f446e8d9c952b2a5420b8e6c94eb1b6453a83f9155f2abc2558ab094eb14a42958ab918961d443af86d91d890fee294852b1d160fec53a8abf1b4a2b1253aca751d15046e08d871494eb14a453a84ef14ed29d62958a74a57714b429586e0a47314b4295852f07b20f6c2a9801708252906211920887f73a2c62587590ea214a40e881d90a561cc43998a4107f606c46608e6d08ee39f434684c11ea72ae4762c4ab15790fee5208ec50eb21d4439883fb1896077c296875f0a5e1a3423b8e7d091e396c1f08f5301e20c441ab4f538a5e14b4097800d07b5290670e8e8b0a5207440ec852b1aca06bc0ca8a4714822912762c7590ea23b0e34c87309c170424543d2bb0cfd0fee3ac875107f61cc45434a4189da2902543ce8b0a522a1c7058ac509e62a9a705c4ef1b4b13b45554a879d1614a42958ab9157e13e455243fb9d1614a42958da5150e382c34c83fb1d862ae427e8abe9d8713c427b8ac49c17369454381d103b204ac0d74a879d1614a42958a89150e13b45414da59c1636741648e1c9b0b037c2244cc7816a4d02662c52d0a5631f42778c84989723246258cc50a5a2fc2662ccc51cda191c74b841f01be34ba662c52b0a5e102c2068a950a96003c4298e3e989714a42978448952b14ac297924f0d5234bc2128e96919314a4297844691330ea4434d2e510611fee0fa877b0dca13bc1c393d30fef046c38b479b895e12d45c54705801a152442946e18782494a354c52b0a5e1a962eb840a8a331e0428c46a389fe02240f2876b07124c449ac46498dfa061c1ba45cf87120e0c54a45cd8ede1b9499345c58b92054e2ba81528a8f016c98143fb948a4e9452343cf8f0a1b7a028c77f0dc100ae02880451d82361401582d91dc900ae1e788c9008a3b04073865300563b949d387bb10c211742a3848f1dd2166477782998ada0a621e7c0451d8200ac3df86a280a300ac3548d850af6014416d820b0ca650ac466418f88820f6a058c7bf10d20424259845c80a31aa46c2857b0ca60114015800d00a250dc11087dd0fc62184458845d0cfa123424786c31d9e4fd476b40519b0a15ec32980450056014476482d10f350146007804500a21aa46c2857b0ca60f1c0158013002200341dd80b105761f743f187df10c222c43ca845d091a123c76783df0b1a16641e78ed71db21b0c2da86770c4e504a058cccb198e063c2b3866b1b3e02c4761418f998a33242bd820b0ca60ee42c687f708223b4403685c5056a088476587dd0fca1f8c43087910fb61eb4458845f08ba17342e7867f0cfa0fec26481370e0a1a94625808d113e063c05381c68b8b16342aa8ccb198e082c15882af06ba)) (q (ReplayFast.packedGroup 6 0x14949c44e658bb63f4a2c7c5730b1d397e16c8e988b8b105c2e24dc9807637223e4c3810f91393e1ce91f49bab16546ea4d8381f2360a64ec5711939392e01b82ba999f00ec6674dc78072371a028c39900a133de1738cf684df15d41374e3f872a47b271ac0b5268938860ba93209c3b0e5491a480980622022685c03f1a1538561c193ba9c13079c9844e0383fa4d8a479c2032485098e37d826287670ecc47948db841e236a466c20b119938063c192ce9aab15f46aa4df389a610426f8c6bd26f5379e2ca85970ec9379635382f88e3b1ddc2f4871d266537760be84e49baf01641ed4dd58ba615fc2b34dcb8b3a0f726dbc05503c136be6d782c5058640a26d7cfff05b643f26d4cda9221e0b6c8024da9858a0b0c81a4da3a2d20b148754d9387e60f9c8614d8d815a091c1218e089b0707640eb8d778cce0ac2495c213077a16949204929925224ac2b342df853e0b7a6b9c60b015620cc41887b710ba22e498a80d49ad71dec8bd4d698156182c2174d5d84121e3c29c4d5980fe13642084d55807e36ba6a8c07504d9352e3a787570e59351e3be86d89a8707ec1d74d3d8d261b7222ac03b05b6115267dc52d0a5633ea697c5290a5a14ac58b8b2509da2c9a555c4ef155533fe17182ae99f713ec2788c7c99db0d0c0b24cd78cc211aa3dec7bd0fc6088266ac03b23de087a667c2cf043d29d61f48a749997082c466926311b532fe17e8352995300ec8f54a7587ea29d264ec253043d2af601d810894eb14b42978ce907c23352520c0170141223e3618b4e8e07191c14a467d80ea09aa28fc2fd055904de294852f1b09029e05386a9026e34f428f8137014e36940048d730cfa365c1f78d8308ea364c381847f1b511c0e2b586c30ca646b4616858e8cfb11ec1f78d828b1f1c2c33b451f826e368a22bc6530cf904de053800908ae147c3818d69026e223c9728e80826f14b429785910b1e04da447ca410ae2082c295852f111e171c2054a41806e1f744048cfe91df007c097488f87721fcc3ed8fc10cb2194c1ae8df3150e3a82381c0a700121c0c91c83e91aa91c0e28f85cb014e00dc00485710a5614bc972840d0816005c2a9925f111e23bc15d8809048e1c0c8fe48ef8b9614a429787e50fc21eb44548abd1c49223e2e580370ae2082c213842511de11fc23d8e9319f639e467a86530772223c40448ef806e15c41058e291c7e38d41da88ef0fba202467148ef8b961fcc3ed93fd0cb2194c1ae8ded150e392a381c06b114e1fcc12e8271247e335228fc0a71b4a351c6d28009006e15c4105852b0a5e1c0c6ef92e5081a102c6ee80170b8e154c1dc925f1bae163c28f87dd0fca1f6c41f86531482379423f8dd48e0700246d2847b07de375228fc0371012335a22bc6a9014f29d422b80a70e0632a423d851f193a333a28fc51f0b9223bc004856b08e2082c65f880907de338a65fc3b70fba1f9441f8dc71c6a392c71f86530fb5327664e8d82995329d423e84568e0723bc28f8d8d08fa002473a8e1508e23994329856b0e1a482c16b8702993b0fcc0044abd9a9617b2477c037007211ec6c1451f8a3e00dc6d1451f9ce201b42388e81001211ec23e851f1c8a3a84420883d0ade106432986c30f5e22c4048867d0cee0e2c71048098ae2485a3ecc5710575147e004847b1c8a15bc65441379cbe0f846e540a794ea115c23d8009101204dc053856f1b0504de01c8d82814f29d422b880908f6360c05384191b19029e53a8457101223bc420847b157a20e46c1883d1162218400487af08fa0ecc23884eb0a3e35dc6d48d93197e363410880eb0cb21f6403684c900161174048808d014e04dc0f287a10f8e1b0c0cc82c10cf92ac62ec826c91df202423d8ca91b052026238847d006e00242b8847b1012392c65488410fce0aec1298d04901300dc0048571157a11ec4048ca910821f9c55882d7058a379a404c0090ae2082c55e847b0ea21d7c7178e351c7e37b41db80eb0cb20b1455887dd10121f6c15385c70ba20d746ea88ef1b6e091c64e4ca98012371c6544abd957a11f423d80090ea21d7c36c8d831b52363420c86c317f132a671783f319d92af60048abd1952091c1298cd4995311f43a8875f193b1b642968b470a522d2c2558b4e957b11ec296852f07c22af464e8251195238041f28e0299530b843ac81d905fa0dd49bf4c9d993a38bc1f28e4e993b14ac5a4852f168a0fe45a14abd8ea2074413e9391002e08e417e83af283d115e53a8d5908ae2af46a883e500112af600487510ebe11e46b586d90d8611b464e848f1ab9115e6ac8a750012355455e8ca91aa2115c6b485870a5a14bca0183da88af14bc29683e11a86332c025824d005a11b46ae820d00da0edc736856b0b92115c3ee82bb1a79115e3c884570fb532a600483f319952af600481df0ea214a429681d10ebe14ac6f88d5102c611e46b586d90d8632d465484ad157929d604281d103b229d46978d611ab206b470e4e6d8a5a14bc2c8858f1a860f846aa4e1d883a35ac00487510a521d7c36c86c31cfa2c742788c909a5f29d46978e6d1c3a10743a8875f0db214a42968e7d2362324408f84f1163939f62958c8a9c3b34bc53a8e1d1cda107423a80090d8614a42958e870982321c296852b095631f2736c00907ea33b272dd36f085938fe296852f0b22) (q (ReplayFast.packedGroup 6 0x4a6281bd04f049a094c81b504fa09e091485154cba37a05a2a64c577043d531e2be9344a95f15d492a5489a95e5222a62c7570e9e1cca434c77910d24bcaa47cbf9097229baa44d48f2911530e1bd8bda8143004c01080a0a98316b431749b38eba1674a279484924324844d954bf934627344a489bf135a276c35384f50dd552663bc83a89243526419c8920a8371d5c3a7941aa97b0f9c7e654bb85f6200c13b5467a8ce2bcaa5cc155201152de34786daa96b12dc53d546786f62f7294dd2ab28ce4a6aa59c7790c5952c625a93ac960f291c9f08b06a95f523c0f681e7148d03f607e8486a95b1b940b884f7099d4cb615982ec904f4ccc413932c98bb4e1428e49b3936624da586cc5d06fa0e245864c5d966e0dec62e549d8eba52728a7d43f229d52ae0e981db010646f2a54c5db0866102a115c22b1bc945c66f281bf837e0d8a61ac50f0e5923d661a916d11ea109c211917091430a7c45088211c29205609581b2845708ac40a54a78a123572a52c1cb0a71206628a87309007200c40c54a3a8822ad23e8c38b0fa152861c58c589d871d5c3a785151d8549663bd9258a6df4dbc29954738a161cb21e8c2a928e60dca027c04f07a1527e1ea805ca93b10dc9bc549b81e61202a4cc9210642246a4d9c9b3063e269aa4bc41508463f528cec17b233a0dca412c8b9104952568998fa7084a44924f1c9e3096e24d2a49c72b08e20bb2811c4192045524633182ae817302e402e446588ca128aa47c1f503d207bc51f548da91a0fbc1fa8f36a91b44fc1f88f40a91737c455a54858b3a0f62561c54929092ad655a8ac2a8835134a205489953a078c588466d8cc619b2a43d48729122792a43c4b5290d522625489d6a90f12bc4e954858a961892a41c4ff09ee321aa40c385070e2cdaa3fc5db081d51f6039807103c151ee0218098a8f301541ee54778bba09aa5c6cb9909522e32a3ac07d03c150f63a7875d26f214e42ce943c822346f40888028a8e7074c1864a4187820eec240499b801a2902336c66d090d1f4637284f702e21f42490c921064e266a480c901064e23e2a38c29f14d551be2ca85bea8db006c1ee41618406185430b874f0eba4de4a1e8538822304440b054578aaa156c31246eb8a4e38843759456a8d72eec1fc8bbe8fa306643e88fdea8d30cac5e244678a1e119aa0dc69928352b9e5738ae306f62ed2573c38506f22b9aa33c18304d5118e23184a2a8cb074c8f154638d264f0aa30c041025d517e2e985faa8bb084c10b830aa8b71d5c3a794550e5d51669e886e70706237c38b545790f22282a2ac5d30bf9514e57a83891839453ea2685669f6f453c7db9140a8a30e2c574544f8946127c0a483dca89b0f041de849e8cdb085c1e0866d0acd244e48889130acd512e4bf89810acd25e64bb89790acd512642e92e0a88f04fc1a392969813511c60b84a91811511e25a84af1809511684383e72101510e2d685b31699510630184a4a87f118c944543d8eba0f6494484712585495e0fa877b09f2495c19493d2a4b307d41c29258a87716cc59d54399c42216642c8e34a183364c860432da8720ce41968a66a87329b41998bb699ab039c66a543787122bca1d2c77b03da13e492b83a4a60f144c9835435803e0064064524783d6040c0449246a867052c18852478716491a984cda91b5e0fb492f52ad8e9e1d7436c4fefa55a14ca6d4cda91fde50c484e525fa612497aa18c2c705b6417aa15ceef058a3c7aa0fc1c909c932ee25b84bb1975506e28d8730a82b145424554138ce64572a01c2a925364ffe0e98310a7c304cc6f2525989f649629ebc77b24b1234646388d09fdf36a47f84daf9b5e3fba83dc3f307da41ea9e7c03f24114eee8ea814ca24f12c46044fa9a24e3ea47d084171f454e9e7b88f61083e3aea1e8c59307a14e9620b83c499973dd46658ed8a723052c18747e98fd21f729c4cf7122fa0f9c8c6537ba8361f829b7d1bf019d4db68cc8fe1083245f29b1c1e7071223829acc87910594d1601b8e2527f60aea993c17126da4e0a990d3151eb20f8c7a7531587e20fac8b353118206056a984d4371db60b0c791419fa3f6100a0cec19d036e067a34bc7570e9e1a5a981c2db1aa948ae9158b48a48f13f49999247033d1f263b687c8a113015c11f4fefa1123fbc1639056a5cb4834188508fa1063e4420c908ea12f061c1bb408f811e423c8418415212d4b3e02d923ea42f015c90b525fa86e3bca8f6c7570e9e47b2929cf5b1ee60f947a85239897230526dec00d1b7948d61958b408fd73f9c1639038845f1fac1175217860608fa908d2111dce0f8c774521187d60fc483d51fd978e17a45dc51f981e20aba8fbd1d5025d47d628d809ea3df0fb41f99166a3db145439651eb8a2e11328d8c0f708d5024e5a58a4d095a2d1a047c08f20fe106c83e408f882e1084845400181260004047519d85c206aa8c0c4b7149945ee25b8a6ca18705ec1b94be1a1860e1c1bc8be0a1872f641c08bec9fcb2d045a8837d167d3f4e7d784171f553f067e0907d083e3e227e0c425082e3e2a7dbc4191f6d3a8603a809c9d3b2fec5ed837d17c53a668c0919d08323f9274bc0f5055d3a2e0fc81aa9d0f2d44565838916813a0600b826a9cfb15342a482fd1b3e00641594d018cb2340273ac03727fd35be01b8d6e9cdb) (ReplayFast.packedGroup 6 0x55c67558ebf058a3a92aaec59907b106160c2955caadf01ec207556d828255ae0fb8162aad316142fc5567868a350aab2c33d24e1558e2928b16aac3061c37e8372a3970d3c8e548d991b21b22aafc8a7240d55760c08028aa2b54542b3555b83aa13a298cc1872631556637a86f90acd555e2308c86aaab15ec38782d729a1554e3f394eaaaa309f4967554faa66064c42888850a0521d63f38874aa9b118463c554b8c6e1d92aa4c5270a4601bc2e884049e170ff47859536aa8f1e14a8e55458f0e5472aa1d2691c1d54e6a9c87dcaa8301dca9fc041013954f603b809c993b0b6c64e55338a4e148ca99553b84e20a5222cc6530a46149422c55378a461484a9b55398ca6148c292886108b149fe29185250ca649fc1e255378e16140293fd27f08b154d62368e9087fb149c29185c907f954ce03683fea88b064c28153d78a461494073845aa1ab0ffc785c8431101100e2e484029b7310c42dc47cd8f0e2de2086c0b502191f2e0fa93d68f870e6c35987648f6b02046dc45b980b654d20e1c5b90b6e159a0cec013004202720add0d521ae0fb478540cf83d6040c044819d0f961f343e187b502b6070c067507baa6641eca2249fd93fa018452755358b4a0f72931d263044154ce7778ee707ca3ba24f8c06500c627c2a98c6b9094954be2a9854b0b8154b633382aca7d315ec9f4552b9e320f8c78b46658cd219943b255298d6a1d9433484a6aa4f166c11f49f383c607944f948d191a23f7aa92c65f0cba1d92958c0b52561548e35786ad0acd54862868b78a77b07c49de551f869a170a906c6b302964e44251831106824832985c3472615547635886d8aa3707c402f93bda77a0352a8cc77d0e59545e1a788f2aa2b00842084d8d8d06351a475c39b06b223ac6c68d78aa271ac4252551187b25214a87c5a10ec954366f385baaa174a140d655098f0e14e2a83c5ad16c154161098286aa0746cc1435335a66a0c4266bc48b19ae120aa80c1f1074d1ffe306827b0ffe53063b894c0821b18449a1810d04f551b62ac946ca9ff156c8db54fd823e06ba083c60b020d53ee6eb8162a83b1524a0e54f9a4e20a6a61bcbb5186e2f1aa7bc5df081553d62ea85fa84570d246a141b9837206dc11541bf905e20ac40b881f037e0be2a79c68d29e3146c39a52e5829637c48f992cf25c94c3e34c8734a5df1a346a348218b7216dc9204801827e0d6a1b2c801249220844158365036e4bba086c85d1009041e3bc930f0745000e0868003020d53be2cc85bea9db15fc2a985d524ba16f26d9cdb3043118a61fc860b0ed617a427986e50c5222f4414885d09a207060e0842c959f0df45674b6b95a22dec1c18b6a98e71ddc3b68c72a9c316c431544558af6115272fc5731cbd536e31a94e0a95f15f4a6d53e18bce52ba231c6b508c50c9e19393e0953f080c54f531d8c224c7264ec031193953ae2bb8e4aa60f1bc4983543f8d6a50fa9c8c6bd27214b3e2d292cea8170c54a0544938a46124a72dc5271cb502c607380b0a9c71a6417754cd8c46185c14954c3866a2f8a6e5c4371b95524e31994cca8b716542c185bea837159c4898979095a25c2a01c2570fde20ba9f7c5db08154b465f194c315d518962ca86248f8b1f141d050c983a61392863c883107542c603f84dd03113bfe77f8f868d2f18f434b504383ce41127fdced51ff6065c12994dc9ff7533c9518f9903223fc41228ffa9ddb3bb48218253048a431a823c065253d167e2cf823a8c5b1ddc968862ca08b4fbca4c45eb8ef207b42f588be9e072d045a7832116793b0e5a08a4d06722d3a583cec320d62c1c7784ec39d862c1c1218f029d873ccc12290b0960f093c12490468d2f2c1c34b945a99772d046b58b4a97bf2dc46b58b8296632cc4864909b048a3dc2598cb311de2091c7814b3184a64112583cec3160e538c5984b078e9e4b6c3ae94cd2146506c18994cd0ba6179c06f87570e9e1d745ef82891c020cf48278b99156a1a6424f8731292611c414e9403160e32ec5605403896e12d453d504f8b3a10dc3124bdfa9d6413c5ef84b528cd413e3ab875d209e500c1ac829305024aac1ba82e1250953aea7494cd209e533aa74cb4b096a2d3aa73d3ef25dd535e0fa81e915a12cc6a6b8446960f16c431594e7116e4a8c40b8b071661539e0328a76a8b71a64a2d54e59d660f9475d54b387e60f9c8c74ac78b6616c456353efa5be52ca838c06f27dd3bfe837841920e13bb677f8eed048e3db2a33d46717cd3e667c782451f31538e1029298a9c3161ca2a54df9d4e091c75d54dd9f1e09347c15043a12a0934821504f8b3e413c142820505253be677c8358a15f23747b350698af24272820d08d049a4102822d047049a426a192c337064a2f2a81dc2ef1df30bf41764edd88f21cca125d03b1df23bbc76e824b1dc53be677c825104863c0277ccef91e6140ee81d82550492093c822503ba15e40ec1269068a15f094c12290aea9b715d42b7909aa9b315c42bb857d22f9535e31182929df3091c77c54d58caa19fa81fd081207e093477354d39e1e091c77a54d18ca619faa67d4cf1e823b941238efaa99f533c83a824d2079533e1228253216d53362ca91818afe16fa5c6d18116951e6e3cd8b8c97332e6425a84b714c12e6652e84bb1731428e3478d46a09f0a14149823b067a))))) (q (q (q (ReplayFast.packedGroup 6 0x13611780490a96154c20f8427009a214c00683eb041e0f74218910108f24412107d0f908f243f2026c22f02aa039c0248035083e194c6b0853d20b2415c2f1904b041e01ac026453d8a96154c429905908d300341dcc43107b901361dc804d091e002c435845c845f109c024854b1e3a11b423c8f1b0056214a024c427009208bc78e846d1e3508be024822f08da107c87f840f08620fac87b42f18c961142117c427083e4404207843101c5012620f84270092440420784311e3a038e1f590f8809311e4024885300560fac20f80e3045e441429e90fc845f055446e40e3a0b214f482b4049883e16242c18049220a443c69a8d7e8093160c20f84270092038c236910b07d2021a071c58321fe441c69a8d6c810f440469a90f880930eec1e3855101c600a40248583083e021c82c8d351add021e07383b9006a082c16d88cd1cea021c3ee40e38b0616242a48035083e109c23480e321fe416488180ffa20a194c17840e38032038c0808411097e03fc0a283df1ade08bc8878d7f87d243f26b7d05f07d2415a117c8cd0fba218411791071adb0fa487b446988da11a420891009ac30b6c6b74d4d858a0b5c16d8ffc9a5734ac16182d521d134ae80d82bd200d3466359930a8f474bb4068432782661e8c1934cf789ee4c9a67ac789239502460368197083a0242677c2b51aa917062aa854d0b8132e614f90dc979f14b49a34bc98cce0aca5d5c76b28512e9e2a685f8974b122c6f984869747194c073940881af039c65482d50a7e4fc2068c0d10376035a53ac1cf03ba058a52ec76f02e213dc677495f86f64bcc0b7939285ef1bcc93742778c1a089417b8276924b08ec11c85531d0105ce1c0817292471e24ab348cf82fa4c1c28981af2a8206c2401c26700f251d217bc80305ed203e1a5868f0db91fd61a287e98d661b7a199c333178a0cec5ab4333865e0ccc5c247d7924a248c01447a98bae10423c8d3bb03c115be2b790688e2b00dc11093fb011519e69d08c1a86cb15642a885bc85eb15742a785f8854715241ef42a18aa6152c2dd425b842a5412114cdf1259e4e42113c39d0f1618643b2411d8d660c32033cd7f07361ea408e806727da00dc12d8d4d044e37a46b682db0f222eca113c0ad07360b0c11482271765096e6bf8067006e4fb408e87a9015a0e641cd937f1bd208a41138bb3058a0ae47238dfd19ee2cf2113c20d05420a7c112822712be36ca114c39b073a2e8414f8ba280cf1ea468c806727f2096c6f4411d8f5204746f482291a324fe412dc25b1ba108a615a8d7f073a0e5c01b82292596088472082f51b8508a69f68397073608a45e5839d17460ad43d48d7f07321f743f0884311520a8c6e891b3281a09a47158e410b8e1c542bb840125f6100c2f68cc706fa1b941b242a3823a37a43d4825b86be3832114c11d1bd20ad470687a905460a846bf8399073a0e5c1af8dd1236650349fc82691c56390468c85c7076e1c542bb92cb006e4bec3ee87e706fa08a45d3411d856a1ea46bf80ad041a0e641cd839d072e30840338e31006e0ee43eb8d4d05c24f7c1728dfd1c1a193c2ad8e47048609a42bd82191ba21f743f188b1023a19e412d8ba68cf30df41908678823b0ad41cd839717960dec1be8ae50cf20474a108a688faf0e6c15a8791167a1e441cd8399184238c407380671afe02b40ee8761073a0e5c1238291052611142518e3b0c822f443eb8bce8f230e6c1cc8c211c62039c0338d7f015a07743b0839d072e1e44123822505220a4c22284a31c7619045d68bab0faf39042568d6e8f230e6c1cc8c211c620ee46bf80ad00ce00dc9f680e7041a0e7410c87dd0f22089c59c47a98f5202b41cc839d174a089459f47a987360e645e4479d806a064404847978aee4864a754715873246cc9fc8e2b083e3462354c39907360b84155453d8862103a227c5cb0be10c6e107806b0f21029e0538d96826f14b4297955c814f04dc67a80a71cd214f4295852f081610342a582dd801e214a053c44f1d2615ec69580a7063609146e0859b05ba14f638a8e3885bb160c3fa40a780da0edc29e803704160aec38a87dd1c721e4416e8d611a1e029a227c44f0a7b14b4297804b009a32e2227cd2b0a5214bc227853d1cd2107c7478647088d14f6295852f0d52102c2068e8f0a96003c21288531c71113e695853d1cd236946ef806b0e2a38e42398e790772113a29ecd2b076e01b438a8e39089f113c16e853c889f00dc10585290a5e1e743cb87e50f52202404680cb0012192c22747158a5a14bc1f983e70012557472a453d88fe358229dc57f0bb21f5a22fc57f0c8217ea16ec0e701ca0b7218dc009048e29d2178c2db0d864fa216ecdef257639e2117c65308bd06fe2c3880683730a2c225418180d606e207fc18101fd06e60dc853d0a7608bc12e41b9857606e43ee85430fe609720dcc7e9057505ce18d829f0d4e1b9c3b4867322e2203c46788df05be0b7436487150ad606e44118e1506c605cc2d9803b05761f943df84bb020906e633986e70ed20a7c18d917111be1c5c27586a7119e1b2440782df05ba04040df81b911c20ad417886c1102e0bdc1938de5048e04c425a8a5d1aba0d4c529820302c9297652e8b750402058a0dcc31b053e06e28b8c813103e45c2abbc6b1093d55d634886850acd55ce1ce86210ec9) (ReplayFast.packedGroup 6 0x1d7421e89cf03a61d5427489dd1fde24dc34f813112360be4409882b10362174414889309d607bc4f2851513d6270c71a86e507f22634268844d036e1dbc1d441ef83de146c9da89eaa0b30ef41e08d391f823fbca26874d0942072c3d381db077e1d7421e81d30eaa13a42b08027003a008c00a9171097224b449391cf121e06ac9cb87d708fa0abc82c8916a39f3fbc25c83bd078212840ed83bf289a1d7421e892703a61d54274892d0d3e04c448d82f9102620ac40d81e902e238fc8b68914a2e345c4a26869f077a0f0469c8fc11fde1d3425081cb0f4e04c448d82f9102620ac40d81db077e1d7421e81d30eaa13a449889db139a473c4a481e302e245b471f898aa39f158401383bf03564e5c4df847d055e265482cc3f9220a438c16b9058a2e33fbc28a91712397145c25d890ea2e351343a683bd078212840e5869f1a723f047f787a70262246c17c88131056206c0e983bf0eaa13a40ed875d22e20ef41df843d004e007401180150fae26ec4db81e302e245b471f8986a2e351343a683bd078212840e5869f1a723f047f787a70262246c17c881b1052076c1df875d087a074c3aa84e909d612ec4968939134e249a8b6c5410899269e1fc921e92370ef41e08fef1f8234e448d84bb134d1e9e18987a6899f224c41484cea2bf1acc36d48e983ce05c40cc48e589d61fec88388e511d2205c41a937326c6274c28b8944a20f1b943b78716a20725344ec81031ffd416e1de83c12212123c87e5057a20a3e7c20c90f4a0070ef41e0905b091e415a7ffc3bd0782400c2478ffe9a0f13ac1dd83c1128626ec4e4848703ce05c470481011b5907660ec8764952b00fc2be84151a0e2a52880c6470535202e359830a854f03ac1af82a710164a0a6e3c8431072371a87fc125090d43e60bd836e9243236c20b87f32abd1e9e1d789208c1f1e9c421860e989331243e6869c830300dc0c050f78b92105c2f650698afa0aea6a6c60d0c16261c7de89b69a571d543a586da97571df4a5b49df898226d24c2c023002a48724bec7550e5d25be2769438899f235439c8db2892312442674947928e277c4a6444d889a0a244b345659a9a34aa226c44d127e259c2b28fbd051647aa47ec305047d11364b3844d11f925ae1de83c10a4a149c4938fe9139523f647e896f011225aa4b7cfbd12de02ac4c281e5051625f43058bab12d511364b3844d0ac93e66a6e82531f31113614585150899412e0e483ae8acb259c1dd83c120d2412c2b2868d090115961dd83c10aca3f6608f84828acb008c00a809d209643b40fd801d0046157400a91ab0366448c0d88815251e3f641ab826d266a0c142b250f1a1e227943bb89e8a1e31dc43b989e08acb15940118015077a3574a5150ef96623bb438894ce9ffb15842a783bb0782120c7fe8480a0970a2c00a8023013a153c2ae83bb077e17ec82550ed83f64a62834c9670046005404c906893bf277c4f350eb804e0eec00a83c109061204349812ea11f1d2c27049df89e2277a841c7b701a941de1a59270a0d341a42a7855d051617f2834c3bb077e412e47a896a928f251c27b84fd13b5251e4a484ef128d40063c592d89ffb04ac34e4fef877a0f047f4c14109413f06358944c8e330e0c38c444d9f7a113254fc781153d29063468a409f7b188c1de83bf018e10f278dc1d3039606ba763c1cd050d3a4e1dd83bf22da26fa39bc0c70e6d3a3e0fd81ae9d070d1c9b34e818bd218b273ccfc1211d39d62c285fc9cd3406483b82db22bd0afe15f82d71a550afe15f8ff305823fa215fc2bf05b241825afcb5f096e293a72ac4b714cd391e39487230ec92a2625d84b5151139062188e829c770d0c9534e3983d213c47f74e319c623e2c01c907c9c6300dc01f8fbc96cb0cac18c8b649c57174c2ea87649c1b523c5fa4dfd8a96503a232c6b108c937ce3ae874f0dbd37bea6c94af210615ac84046838d061a2c2b347f58f121fd26f6d23914f137a61ce80bf00fe07826f2c6b10d7a0d5a6c7c7831b1d0236036808c9bbf3fc415f905e9ba31cacab44dc38282370635884a29b6707a427885329b5f166c6cb4da5aaea54726cbc13f211135fe6bf89fb00ca27ba6bfc06300c229326b7c6bd286535b63c085389ac3091482a44698862375a024c049084a3c5c1fa84688a7b177c26b841088d30124212841f21da11a421a853d01b6112a2f1c0810bc609aa234c049084a11a487583eb1e2d14f602484250c9643c2234c049084a43c40338ded084e43bc20f90ed086250bc00b8059081a13640f0853719a108be03d84350819083e26b94f681ff192c2e1408787d643aa024c427009203fc10783eb010d083e76383c908f6160c88540ff87d2021e024841f084e021c0268fff08f643e2043d10108f64002026cd350862214c006800f27c60f72024c41f0092003c026808710a6160c87d8d352205021e213841f0092003c0268087006a0404429858901fe34d410790571b5e1b0c11740ff806a03fc82c422f8ca64fa2043c853010e11b487b8d3521fd013629e822f009a11b4024800f006a0b6c1f484690ca6237425d93e88a7b0fac7704469a38e441a117c04d08f2038e1f58f22809b109c1f58f1c8093107c21380490aa608bc026846d220211a4071404d8092154c20f804d21fe14f487b846988d2473a29ec3eb045d)) (q (ReplayFast.packedGroup 6 0x4c6005894d001615741dd83bd011202bc28a80b3091e3eec20b83ef1f9e117c7e640b387760ef41e08fcb07c63efa00ec3bd077e02cc21f84450a2e142400e84b1121e24b449388f9079a0fe40448fc88167145c28a850905ea00742588933121e24e449685e913960fe44938fbd088224549c688f8803b009c00e8023002a12c43eb40af877a0efc1e08fc9091e3f42005c97300163fbc013801d004600543eb8fc10976270a005c3bd12e651343ae83bf078212840ed843d03a61d54274891b072604c47f78fc11a7206dc27583b1077602bc05990f103de18440f1821113ca27744e78db307f222347188877001508460c583bf078213a414e84b9139a27843058373297d02ce4b98fef05f214544b981b7053a02bc05983bd07821284098891b1f8213ac10884cd03c60e4c1d883bb077e0fe4718800b10f6216c9a184bb13d626344f492fd07121132059c3bd289a1d741df83c10942076c21e81d30eaa13a448d83930d3e3fbc7e084eb126e24b449389330ee2182c3758373123d02be1de8973289a1d741df83c10942076c21e81d30eaa13a448d839302623fbc7e08d39036e13ac1d280af088a1dcc496892711f20794059477392e60ef41e084a1015e11140db83a512360e4c0988fef1f8234e427581e3042202cc266c3bd078212840e983bf289a1d542748fc109762772059c3bb077e0fe471880b284230ef4a26875d077e0f0425081db087a3f0425d89ce816705c429183b1001621ec43f885b106a1f4c9a180ab11fe2434480916c815f06dc4b983a5077a51343ae83bf078212840ed843d03a61d54274891b072604c47f78fc109d60ec41dd861103c602bc4f289dd139e0fe4718800b10f621dc42d888d268614cc4c6877b089902be09883bb077e12e44ed89cd07f238c40b8852303c60e4c1d8800b10f621fc42d87d3268602ac4c5828d1215002e0b8821111aa13343a180eb27e6396c43580af0166002a308c21107620eec1df8931126e24b4493896b0ee607a40b883f91b6638c444688770f42133405780b301d61e649f943a5874a07be1de944d0eba0efc1e084a103b610f40e9875509d2246c1c9869f1fde3f0427581ef1262243c49b892d124e25ac3b9851b07f224e437293c91066227c3088915089a07d419083a883df0ef41e084a103a651343aa891b053a07bc25c89490faa265414f837313591f560e581d3272d07be1de944d0eba0efc1e084a103b610f40e9875509d23f0427589e5129627744e781ef111a21dc71083731361133e7e084cf096e12ec4f244cf9fde3f0449884b5126d0e967f782f99f82472c28b894a85d310648a84241824a0d2417441b7836e1f5417c89450a2e521c4dc851713a6146c4ec85610a9e15741dd855707823ec44c984cf090e047c49483a50ac2009c00e83bb0aae0efc22689671312248c4cf82af0482254c11290a7215210647ca44cf8a2e274c4ec85610a9e15742ab887908fa19bc7d889930a2227440fb8cf51d06259c4cf838711c90be63ea82f9099e250c28d89c8899f1f544a682f9122e133c49f8949128212ac4a5493f8faa253417c8917099e1c040a7811f1f5e4a844e186931302264248bc027003a008c00a89bf095a1f5a267c4eb099e2524255894b19ea496c4b344cf89d607dc288811f137e26ec95081ab0eda1b94337817b0e2e26ac9be88de85f31f544a682f9127e341c7d784cf095a15842a78917126e27ac08f81f7254206ac34e81d302f605947d689b0922f341c3ea82f9127e3ec44c08917132e047c0fb8cf50356259c0bd837d131d26067d88561004e2604157892312ce0e1c49c811f03ee3a0a4c0d00313020b5c23e905a9f6304ac34992a09f5f15842a786c1096612ac49889e7023e07dc0d592a103a605ec34e8165135a3eb61a4837d12cd341e3ea851b127d275605592e693970ef41df83c11395253628b8515129a12c448749cba326123c8c2494d929a250c17c8941095e252a4a0c3bb078233d44b383871282241e34990fe8fab1f54257890692f30d2493842f985f225e420c8fb0920f06dc4b947d5836e0efc7d687d513ae145428489b913b227446838fff13960fe497e8faf13aa022422289069fff3ef4220843f1312241c9c689d49a0f0e2c1c4899320ee259a4c0cfff05aa400a3eacd071f5a062c0db85150faa259c93890130716260467a834b0962245a809c561004e00544f58cf506960d1449c8997025e0abc88147d589621f52683cfad036e009c00e8023002a0be44bc8fb10832145428489c3139226ec683866f08fa1a4c4c8901302061f5c67a820312ce3a0c4ce88e5862a2392809c3bd0782404a683c5090a2a062c01383bb002a0f042438d0712ce49c467a834b025d341e0c58d06a027403c2479012a0b345ac24791609f630eec1de83c12276123c89b4fad899e06dc71fc4a912e525e61de83c11f5a123c7d84879896e24a23eac389070a27ac49c89970f4f1a4c092834d05dd134629181c70faa227c43c8490899f15842a7855d0aae25e217cc3bd077e0f048a2848f229506de27583bd077e0f0469c944d09423f047f7869f0e9a1d543ae813103a6072c0ed84e9087a1e9c48d82f91036204c4159059126e27744e781b71296078c0b88e3f131a11349b189eb0a2a270c4f283f9099d06de7e083bd078212840ed83bf289a) (ReplayFast.packedGroup 6 0x6c138864b052906760ce9271127a0e2c4ae82eb069225fc25d8910833b253c00d878f072a085c109821521f206744728e032aca08ac175896311f625d44b0891112fe02a42918175044a017c0f5887f064d22fe1128e1d257a095a43fc35f1de91dde2d790b684b70d142de40a5863a4a9c4d0401b803625dc4ad88d50176096c1448777014a25944b1837d06f2260c34b895c8eef253c4ad88d50176096c302828901be0a344bd89650eee07d4975925b29ce20c445c862f0b5222fc43f48f98426533a120c21704810bae10b834b05d523a64ae896306fe24f2472c95d13060e044b148df8d26551a46ac95b0036125422448c18282544a45fc42712d10bae34982ea914302ac9de489f8b62125a226c1f10ef2113244dc5ad10d1226649e837b12c522360f8949887231a4c1a84309a6ba235a052c217042a0dbc1b881d50eae096a00dc95b092a084c10a896900360e441458619050e02940e681db11f625b44b2894f061222344bf80630fa522360ce855f0042103c2a8801328da214c10986470c962cc443f9513084a107c4b883cd22c10c2610b821306260c7419a830902d2246243fc21310f33e64a6f8ea490ef182c82143bfa782047c1ad43918036157c24a8021081e15440ce85fd072225ec1df851911f624f424a808903ca25b44ba860b01560fe49af43bf8f02142c37888f509c211cc396439192f60efc24a85630aa2157c2ac88fb12da260c05585270c161dac9d988bd116622fc3db885d106a35a498283cb07f225d4268896327a21a7c43b89650f1e253c9ad891316f254849bc84eb127a0e444b8487786fa540200dc55f092a0084207828d0176096c06f801a877f17a44c1401b8abe15442fe801b0ab2004c6e588530b7e253c73c821312f616c49d38245077d1c6619a951a892b031c311825a872305bc1c881e50a4e1b9c3b5871911ce237c42e81c7113612546b4486f8aa2157c900486d8c1607d4a73485ba2b241cc16290e4906f13dc474482389f6496a408c78f24491fde0e583ae8faf1e341d747d582560bb2268c18709a11f4e3ba93bc8f8f07f496b47a18eaa1d3482583728f331a3428d812b0682222c95b82ec8ee70dcc1b787498bc219f238dc27d05251bae03b93128d571abc2d346118ede1fdc1d145618ef64ef22aec387163d155e27e8d6a8a9f002c37b86fb0385134610b82150dfa0dda266c0c70999133e0f484fb01124dba266c0bd0521035e0c880d6892f1de444c44938afe17e2248c4911e6e0fb489f449187ce0f947a0444d9ae652621e0c06127790efe8608d9307da42f20ddc1bb28910ef63be92da87771e241d8c205075d0e963c48d42871f4c74959883685f31d5c39842f587e6436216fc6b3061d0a9e1358374842344847d241c18eaa1cc209cd1791f8610748b740b39d322da48b9841f1f8d009e3ba88c080470cbc19d8bc4803b217441483f903824bfa00ac17b1d1d002e1de83c100160054a2684a10e9a072c29c84ce802b002c01183bb002a0f0410882a71c7e0bd43e689490902120c00e82f90cde04044ca89e7071602cc4f08027128e276c37281390f9e239c883871b12ce179c14780991d2504e60b888e90332259c0f2828f1215009e71f800b04220bd43e682f913ce0a9c4a4801d132a0e2c1e083bb09060404240866f0ac2009c1df9319135a0ac495a89a3053e3854411881105be0c5c4ab40b39c7e002c10882f50f9a0be44f3801d132a04e4153894912e614942b08027077e0f04059876b071e4c6427089ad05621b8c95a89a30d5622821c7ce3f0016084417a87cd05f2279c3b580b3054e252400e899507160f041dd84810cde04e44b98525128e276c0b886e52516239c46f88290922226a17ac21105ea521a17cc00b14810bd61e0800b0776120c09284810ac2153c62442a78422002c1dd83c11fb1084600582a70422274c17a8519277e3ff217ac00b054e08444e98d5d12ce15742ab854f0ac224a401383bb002a0efc1e089450902120c875812f13ae1a6417382e5067227641c49113222a437488c9063152a445a108c00b042243ac25884af126d084600582f5042214647fe42f580164efc2588930854f15842a7855d0aae12a443c4211926212cc4f241ef87122972005c985001506de32c82a6833711f436e40af888e114405e843c803b0eec1e089068017007400580af0a9e15742fe800b003a191c0574139871e0e54226898a82630f3498e40b38c1618344e68fbd1315007600e800b095226fa00ec00b003a06dc0598515053a12bc29284eb0a2e14244a189c31376272495a81710dca26741c981390d56066c4818445088227044db8d4d0ed60f3444d889d0e921f1c41588df10da216c24b92e1263a03ac32c81bb0262261a0cdc13907261b940b881e5033626dc7de843f130e270430680a90ed613420cdc1e50d5604e41c986e502e2149405583cd09261f4c3d0883311ce21bc42f87c7092e4c7421780eb0cb2261c39e8131889a0e249b1910711d2480c0cd8035281502ce005813103de145417a80af87760ef410880af05f2107c059848f1f750be61dd83bd077e0f0482c40af884a105c0574211877a272c108841907c63f3a108c3bb077a0f048bb848f22cd07be2ae83bb077a0efc21f8445120a0f3428a850912120fe40579161084a0fbc4e5845f2305))) (q (q (ReplayFast.packedGroup 6 0x2c6d2481b801655d2405c00b2ab106160058184900b002c9aa477780164d4a3a9c00b10411c7600595228d5b002c98f41c38016070a354c00b299519b600594aa8223002c08846698016375205bc00b016d043e005810e8c6f002c9c3461180163f12306c00b2571180e00592a88adf002c4714567801649820b5c00b02d5158e005924a8abf002c92041478016051a2acc00b2379133e00586028053002c01444438016159a00ec4f30c1617a43b586e5003a239c38943958cd2135423543938016479c2f0957486cb00ec3a94361a35a30b42c74327883e109485f42eba06e534c76f429f8d620f3a0ecc6370c8a075e0eb81d884f31b04a5840cd8a9a0332139c76b266d096e27989a684831bc461a40a584060292115c03f20d1089e01b88ba83d315f42b741c7827a4a5a0cec529044d05d63568d8c82df1dec639413581e21aa2061c00b04e2006c06140cd8aaa19b2052d49d2879028627c871c804b0e4c7364021929e0094010816e804b1844486897b026a008400d8217042608544a78225214242941b0829f12ba0bac120877112fd00864b4855f0aa2008431385fd004a028405281f902ea03320c6d0f300923e720bac0df0149008605280a1042e085401292ab003600842af896312f61114221897712da103c4b4930712de25d2066c51b036606c4897936511e9029613988fb129e0284012825b0efe07ec4678135019a063400d8225042e084c4bf89750a4605d4052822b12ba0a7c81c82d5023e3fd2052c01b01520e540528910831b085c109897f12c235bc480897109662442066c0a1026a33d4175892312c2006c10b8213044a2574488829f00be3bda052c1eb064e0d7c0f440a1927a0284052819d051e0334220896c819b25a410b8215004a4aac4b1801b0aa2157c2fe80cd12ea13d4a1c40a591f6032c052887e82df192c47c4135842e085401292ab12c503363c0933a814b0294066837b12c9033610b8215004a4aac0528899135102960128217042a4aac47480a124e20c4c0f2801b0152085c10a802525560e54109956505d63804052899912a226bc48e86a7044a017c09982fb19a6206c3db81c7031a0332052c0a1004a3804175956503ca006c10b821302de02944d28959126a089402f81e906be3bda052c0a12aca25840128e01014a0d7c09a894f03d3006c1098215044a017c77a4135804a38042b185510abe156448940a58ac615442af85591226006c0548395042e0c9c0308cd8814325dc0508217042a009495588e91132259470082eb122212e44bf40a1801625dc49e81e9042e085401292ab12c605bc05285630aa2157c109855904f204d41b2828f099e42d430680a112d217f4a8a8f972172107c859460d8a1e0092267c97b129e0094109855909d613c44ba86f124de222c918877712fd0d9649e8965104625a209ac01b06ca085c1098d6f12e204d42678610826b0a3c4b2894f25d620cc09a84ab12fd09e613c801b0c1a0d961b289608c1b006c138890b0521133e480880b1212244213cc0130042026447d893d04263e5c044896884b754ec00d40a5814a006c12d828f127a25dc4a788fb0152183447f880504f21cf4267896891ff253c14788fb0c1a006c054893d03d2420a306c217042a009495585630aa2157c2ac88ff00be23a4700891284b7253c0528217042a0094955801b04e2084c14a897b040a183494c890511d2428412d822512c12416189802500363804175833d122225fc482896091cb0b149f540a5842e085401292ab003609c44b2897705220a4c44c877b014a20ac92488e4920b089409986a7297523561bc8315197120763c5922484e7006c1388290804b09cc012419d803609c42228292804b0674012801b04e225944c1894f12c625dc3b7837d25d620ac92486110522207495888d4903b492400d881d11cb331c46ac44312d9207600582170426006c11289611ade25dc29085630aa2157c2ac827527a21a7c188813f28351b9e0fb94fc814b085c10983a707464bac0f6831312aa02944974273804a006c1388611088a0a4209ac01b072a085c109822504e625846b78d1912e2244429281348c23006c1388292833b260c10b821506de05ec49e8025033a0e244b244d18cb23394680419d803624140ce8365844a253a0cec213207a085c852821521420dbc0bd83710dc613441ae802512ca253c4ba893d063a13dc0f38a5d0c22173401b82c50af6498c9fe40258036085c0128213042a004c0ce828f120e24344a78983044a1dac1b290f906e224f4371874b048223544ae814f0716040c0978ff686cb241c0ce89830ed6006c486894f044a0a3c10b821312c61b9c12088e512ba0a7c85242418036253c112860d072a084c175824106ca25fc48885af0d4e4e2c6e2881c920b24144b0490d92c2242e10b82131ade2404488897110162426259897e9017085c109880a84b715441098559042a428482682470486434c12d90ce920f0674147897a920b085c109821506e20dbc3aa93fe920707ec9a8480b868a202a480c217042638ea47fc213042a4284122904c91ab006c2b182170aa2157c10985591306244c1008cf504820ebc4bf869d12ba0d0c3398961044a42ac85d82bd209106760ce89770ac615442af8559096e244c25a8cf5289506764c1819d10ff21fc47c894e90ff) (ReplayFast.packedGroup 6 0x19942434cc58eba1d3c36d4cb98b3254c252ec3990ea224a452e4c8d8ec207742524119823200a2639c71d0db11ad63bf86b50ea131262588cac900b02544024c4181ea264261fc6fd212d30d62c28dfd0bf530c6006809c8d6b1a0c1ef86b50c1930b608187d0985319cc5ab4bcf80120f7a5e4c96904712e8e218844696db1adc3a84b698c6e058a544ca8929ca0fcca5e4aab8efa1f0a551cd3f28c1209e569882716d92a56499823e95133eec7e183ed1d61297637b844294832f3c35c844293631864138801b073a17dc4d84a3fa04640b251ecf7b1f02105c7be49eb8d060f724f4c9e920423b5c1f3902693d327a41f983e51d9d27a676683ed20391ade35d86b708851886138801b0c4218744f3c81b255927962ef875093c311e436e49df8d9a1b4c3a849dd87ea0fa475949db8bb2110a4ebc667236d1b164eb86c70d8a45724ecc1f7035526e6218924c85eb4e248f78f4f07ca3d620adc15b13720bd478649b987ca0f9c7874491892226e489b49d7a23a1b0c88d49d38d863d124e8c951129e18023b9c0750ee6099a4e7cefb02aa3fda47ec5a311f92736a5c8f2493971a3c4e4c77d0e5d270e0ea81cd035d069e0d381a303c1270677c835a937f0b3c9fb49bb80863a824dcd14907e63ce24dbd11d05b640224d8c71d0acd26be3928940935b161c2fe49ab9282110a4d4d07507e63b924d3c2d320f1269606e80d903c1268e4d18f910ad63e3a4d1c5710aee3f824d0cc291c490b7e55f899482872abc156814305bd267e3058868864346d45d98bb706422f124ceca89178922b69bc8c088b2f020c01442df85be0c3c2cb85ba910f221c456499990862184201800708b5265e9e393a2932b30c4542831f184d264e26784a0811b00dc046498993122f12297c81b0a5d067e2e4819e9323199c157441389be104a4c7c4b11961104e2ef8412931b0db4136498b8de206222a7c3990a9e1d4209bc06d026d262625a84af187d261e0c1817f005126165e084a91779260e2548c30930301fc208497f896a2f024bdc39b027e07822b2c1ff01760782163c565058e3fb24bbc69305dd25d620386f92ab610f21e8c2a907a125ce31f89718afe53ba4b7c509270a1d3429c450b8f02142c29c496d8ea200246e5496b8afa4f3a061c0c3050d0f8621883e092d3015c02981e092cf06840f04965882a277a4b1c07d03c125860f3832b262125760fd92c092b7103c20685df09c925660f0877712a915be2bf856f29e9241e35886de82b3241c0ac81551fd5241e77181571d81002600489068d07002434148e78012239a307c0090c1d0e4e004839292af0024a964955801247da4a9c0091bd125460048e2a929f0024723479180121e42401c009100525360048bc892970024ab94949801254a24a3c0091aed2516004950c92870024a3e4665801219924a0c0092a4924fe004951092730024a7647c380121f0a49bc0091bcd014600480508ccf0024333493580124e5207bc00901ed23c600488f09267002494e4931801249722b3c0090acd24b600491e6925300249144927801247823b2c00923bd1d7e00491d48ea300243b241e18012078238acf5f1e92108c75a4593801219948d8452f8e3a1b6a296c009120e0f72294c0090bba0e4a0efc64b2a3d0436112810c83a3064438a4137a59600dca0c40a78aaa15342df40a38b261f6a004c009124e19bc05180a703be1d44294852d03a21d7c09b8ce308f6058c55a852f0db104de1e18136924f028c0538d0508f2338c09bc3e3026d248e0b88e38923f05545d1491d81960a6a297c5290a5e3342004c5290a5e0fd46688008826f2474004813719d20fc4714491d87de384248bc01f04d92446006937089a3244427e84ef15fd0d7e1af84d091931b5407f47ab89de2b5a3acc03727d114ae2bd82c529a90b762d685b115b9028e29482dd17ea028c46482dd09d614a4296852b15461d6466284ad123d1d663ac87510ebe4bbc346863f0e59028e051811f0f55028e051891d09d61d643a8891681470b7429580a2923f2aac55249178e620b7448b891d0d1a12ac58e491d85ba14a4295891d1926321c27b8b1a923b246c58f84ef1631246e27884fd191924662ad854d0bf90b76464852f0a560b7420585290c8e361448c42dd8c8e0b723d2c00d0f490b7616e89191236247473884151c892476210841b1c5d246e2a591e492332464699841d1ce12466213841b1a450b762a5852b0a5e493c20682dd123239142138d1c923310842118d32922f33ec69747f7861e0c4419f82b08f4313e46b5464581564d022e7c5cf147a0df451f43d1867a1e841e8830d0e961fda307c6452a9517469678df0812317443078090922b030406286368c9319241594913830e1bf432483730bc606d498c4911960213dc620480190020c42487c4f924b524363b585e927a9242e35886da921317a482248e989ee23a242cc4610941096e42c825a8ab315640b1490780b236da482d14d08364552480d2e924410b1e83c82c720a523fe062802891f707dc0e981ab012a025c2ac46e78a2205f437348f988c24e14287946491cf239c9e248e982e249d49ac936291cf4bbc346925d0cd2352a471c76b0bd24e0a467c5090a72072c9c2489989f23a02445c1eb00c24b1ca60487f8b3616fa341c59d2a1d002e00586829043)) (q (ReplayFast.packedGroup 6 0x2f2c1918a6c9dbf178476f826c9f3329bc25b8bf49f2f001c6544b358eaa1d2c36c4395872a24c2483c77d120d0b7616e8b350b662b6a7cac5850e4a25442fe4b1d992e31a41c48b1c974f156c5d34f918916121c284846a9bdb37b460d4f8d97ee2d0c2d78bf89f173e2c16a82bd20093e2e87382c3202d22863b788a08f3f236c3cf89b49f033e047c5907f083a3e227c5c41508323e327c0cf8b20fa108c8454bdb8d9a254440d47c997f62fd45dc8aeb0f922f6a7becae3178e0e0c5da4f7b839606aa0e8c2d503a10efe09583be9eb316848e949b18bea26c2620c1dd1881113e2bb844e923713ec48d48e389e6238a6f4c77925a903362ad80cc92eb186c4ba4cff8cc633fa2b2c39d0ac911963358de8828b051423245f78bee17d4787c021088524ce11189329d871dc496949218aea248206bc03b01ad23ae1cb88ea9d1f1af4972493983ee542a2e9c5d31271385616a82d7201530b67478bea985338545f2433b86763b0a5c3c48709161444235497f92fe2f12413c82717052e165c28c29170d2c460f18c2c93c7278c588838707122c02786c2d705824172767cecf070a0e2c25a8c749df3154c77bc017247d2c46619838b1621278e5998c71070a3112356d45d0d5924be4f184bb096a24ba4c0c98103c12dbe07c81e0904f209c5c34b6b9b5622bc907417f82fe2692567cacf16d60e241bd8b6e959f2b7c5678ad08e2b107438a411b8ede046c4704c6f8ed219cc3644a9d953a12c46374a47948e12c45934ef58d2a180a76fc36905d93a4e7498f3e9d9f12d4a408b129d9b07e428881b0826f107c09b4e999d323ad420b8ebc9d33109420c8f6299af120c07b8cd6872b0e542454e93a2aa0fb48a3476d8eda4dda740c38716a10cb61968a7b28d22faa520ca410ea130de3a98930980b4c1c6064be1978e30145db4bd597c230da146c6f3051914ce299945117d907d65368a7717aa07d2738c71d25dd39566cb81ff12d2159491f4e318efe1cca6a5ce3117cd341605c8636920f1c74639871f0ea123ee03f840c812f025404b8028900b2f5453647f79be21c122e8c2251765153e72a8bc0888b0524402428f866a0c7453441f59ce21f2a0b2c44502c90766010860c82cb0a3c0ec8be702ca12d45f54165851e07645f381f502ca00843d38bb709522f9447d86b115d20e2c1bf8bed17b218342a793c4851b1a6468241d99d02241c0fa81ff00420a3c1468c09028250fc7498e3925860d4c08981230736174435e91f31afa1fdc05b91c908ee11c4379805103b2352a749c1ff024a4b0a740c90702ca3a0471884b51d1f2bdc1c48c1e9d03241c0fa8e5b9812050491049078042241c3208e5b0ea61a346824e5b83ea059474085330f4e396a740c1f5004223ea483c021120e18360ba868d25de1d54357860d1a09241e0fa802111f6241a72dcbc7180b0e24571490782ca38c40ff84a91c2a370c0a0954708ee058a47dc11f11f648820fac64b03e9224e378875083eb193422281f50e0a241c72d470591261c142588c049127224c53b4e7194fa13e45374e6d97820e1457941f583ea396a718d43718313856577838918152f5653e83891475224e2548a728ef7003c3d44533870e0e1457c41f58f0a0594147844503ea2f9c53b84b1180a5474346869318320e1c5e041f586260a3c14687050d62551c8bd877b245e07d4419889301be038429984eb25de1a4c1a892e526d64a3c9d54705895212dc53941658e0a38c43c28bd50e0a39b40ff844502ca2d2a5eac7051c623854147870516820084367854f088a2cfc5a592eb1056207c5ea84a9149a2d1c1a6834702824e1459d922b167938563828e151c6338c45a74e159cda1c143c28445169652342548b4702823852736c705149a1c145ea4e45896e2d2a382c64b0e0a22b6456825120ea093c7a0425184a2095477248ada236418c1298f248e0b0a3472284450c9639b438294cf259e0c144564e6d9c8a396e22282789c8f3b2c7fb82451fd90e8e3ba83a29c8b0a343c2844501be192c38286b30db2533c9678347291a11e423f868d0366384472280651c7d39169cd8a769c7f3d0471dc3e91e711c16a468705299d38e69218c089c631114717c4b5169505962548b47121605046e1847702c92f5625b844516950c961928beb063a2f52715d0651e4d0cee19d8beb066a29ea19dc337067629b213cc279296a4eb2714cb41149a0c7c59e4e258d7a0142499c0ad1265388653680651681153e3c2863b0d9e153a2e8c5d11add38765378bf1095a2fd270ad51d08e63702708d0731e7e094c8aa4e0189da13ec56b4db789f236da6f4c36b01f20aca6f3c37502fe26441b84981830a26026ead13104a6419a6e2cb9109ea2b626dbc4ff15b125264a49531088536ce35c85a69b4b0e640f04da38042002c3974d9386e206226c6d0411dd535de183814c9ae717843a84d4d90361b6269ccd391fa534be3c286d90ec21e1436c95471a5d34e620f91389a67164c2434d2f8eaa24fa691cd6f0b7237c2382c23b0e0a08e268ec4fb1ad5341e0a586bd05520c421cac395090d292e2e78a4a9a0b1dfc3974cfb9282199c1764b6d8bea17dc2af8b6c99d30fc41f58da299cb0734936449d893a1d42671c07d04d933662bf85fc998f15e42be93e1213d048603b843c8223048408846659282) (q (ReplayFast.packedGroup 6 0x34f41488d2b050a008c0b38d43027e46bc94b829b181247fc35e943f024a3594028897f0a6622b26a1c0ff1a7a34ac8dc83251f8934f601182011c7134ae07f824a986330c4756459b8b3639544ca43279cf2090c12783271d4d336e67a802284cb09941434c319f4e094c7c2412d8c461cdc0639502804704b40118d3d04f1124e7e88680825b04b401186410afe0084249412d804604b42c1870504f21ac434986db0f0a16fc2cc957708ea0bba4bbd25b17c504b6325802301fe1c1435886930db61e2414d80df025a166c18c829f0fee36e47cc88f508e240ea096c6930d621b6c3c4829b052202ec6628021050e30c44bb812d28823146040939898631a4c35886db0f120a6c61880df0b3216fc69a8fa91f3130c635893910db61e241474c27926e110a612c5d913592eae9c883d91bae16841874b67a4fa51541434aaf8c462aba1e8c3df002e0f425afc6b107bd2afe0b2809e955f031c14343d182ca30c41ef426984fa249414883d104d23be4133492584fa2492548c017031225a2124c24907d60fc485e4a8f8d021e241dd83af1d8e0a52398c7310bfd124e2e18bcb1756124a546c0df08a116f62c085bc8bbb17742f0892c950303d41594a7f8312002206ec0d901ba1d7a51fc36703111a0614d829101b60a1a33dd1331e66094c835453f8d0214fc33d4119825a04624dbc7570e5d0c5651f831492cb0a04a3b479f8bd22d0a18ecff70f3e2a0418e8a7e8f3f0cd41918c248a5335ac5db432d94fa17a45374319a3724224a89402384f22e3438286b10046192c1e740238e0a1ac49e2802309d60c646958cc50dba1b6c1968bcb0f12124c2948a771ad629b2294c4b700ca4ebc79943198d2211bc14f957729de092a16fc29f0a8d008e0118278853f47cc8dc849f0942168c844402385be008c18c8705053e19bc382854f0d621a3436f8789171a092c148871b04e214a42d88f3121a20fc41f580651c4244948948a7714fa495c3fd804d0f3e44b2294ca79065f12dc60a431985be008c36886cb0632189c0b285b7004235fc7718f2f19b61c142a7881b028a171c49489510a5227945578f331e0e3cac789857708360b0c2f68ec9114e11fc23b88431e4e259479643198046160416f85bf0b3616645c687052aee11cc18bce2b07e20f8c7944293872e0a4a16fc319136e2afc6f9928d062e0cbc14d878505be0f3a197c7890fea1b7c3588a90862f0c5c1978329151e0a6c54686b3079d2a3e3c487f50dbe1ac45474abf85e226de4e687050a9e26dc14482288633008c18c8df3251a0cb218cc02116be293436586d10b0212c425b831917162d9c3428145045247fc9c882330c222abc52e85be95232a4455f8a84952312c41918c26951f0cbc18b8a8f09522a42196c9cd0f121f0c19689b7936e0cbc18b8a68936f293418c8b3c865b299c59d832317650b7e3e186b105bd08463c2829a83eb26dc8314023804607d462840238422008c19681f5013e350c3c6845098eb03d415843a587760e9404f49cda00a3ff47e949958c960a6a108c6dd0c96084216fc99509620b7a108c02303ea027c1d2829a83eb037c011c02302ca09e436e8bcb19b21cd41dd8c750422160c1e481b303ea2734299854e84231b74053854f0e0a0adc0a282af0fee4e447cc8db9042131d61dd816517963364714828f18ea160c2df85990fed31d647a8447152710c43fb499da3fa2f0a011c02305e21b72011cc5118ea2ad45cc899d0452008c1988a9298eb31d4145845098eb31d41968c5098eb0a6c32586dc98a335fc7718f251e6a0b5c2a74c459f0606447f34c2b88162c4e24384d309150df6615837d18890e0e5898c51070631d2149c39d05230a4c148500b8da6250480f4c71a0160f7a627cc4f070231c262acc6518aa0df46494afb830a23ea2aec55d185e2bec1c48c3ca03f1bfc4ef429382ca0a4a066c2e101992c3e16382d7057a43d2163d0850582415215fc2bf058d15762ae8c6b07162c3a2aec3850ab940767c59074a027417c9f9909296272c34589500ba4f21a0a7bdc1d31ef53fd62eb8d5896df152496240f581ea2dba7d1cf950bfd1fa63c387e89f430d6c1a8878716071acc36c4afd86662952528caff160a2bf4581862915f50c56528831514a52d967e7881a842344841088fa1082a3e8a53dcb65224e29ea5b2c4af097629ca51fc32f16c928f651e8a3f083e109480f45fb8b0a254438f85fa9ea73fd47a9500993ca102a802cbb714ce0cd459d4f5395060cd46174ba5890e122c5d284d31ea53696a48866301f303e407a8da50559400e5e285b32a0d3ffe4f2841095270c5c5494ffd865e0ca45364ff7865e0ca418b8a8c8bb7176c2ef893105413fd619783291531224e3c188929fdf1a34ab449e58bb627927ecc4db09053f4e91a8a4c95572aac1a84fd18f862a5207ec0f101f93f3e2f085dd13bd3f2e3e1835097b71b4c5ed49498bfe1df47ca86d88c6318c44a44fc989421294236874d25b93e868908fa09f8b3f1489283e322513f1e28b88149f8b0fa41f7911e9f831d0c9944bab8e3a2eaa7dfcbcb19b13ef6a8987049f631e1c36c47318efa1cc27d7c1cd0879165e3bb85969f5b51fc207840d0df2277a7d2c697129d174e2e98cd89f3b0d9ca1182b29c5329bca618b42851f0a3c7144bcb8aa6152c2df428f851e) (ReplayFast.packedGroup 6 0x4432628c7550eba1d8452040f981f20aba618caaf23721cda4c0c5d7086a26025e7d0731fda064c7c34baba55a264415f4b5f883210948cc498b847624cc3798223015a08ec11c8bc91266005c00c898a96a749ec7a784271d610956127825521292c3692994b322d20fb48bf491780fa26321b4c5e106d2245c4a644e9901613a257ecbe31ad62fd2569cad1011227fa53fcc71002e006453f4abf942e02245794aa9852218f41434aa1992212bc63f472f8abe1cba4b1c00903c214b4060802880f301e44b14a9d92864c4a54dc0f1128d2a5e1ef8bcf002e0622548c3d907b6154c6924a8f951e3aec1f78eb0951f0fc41fa8fc284ff059413f4a838d5e2d7a525c43503c1273659d8e811681265651d831f15c9124e1b48492818b05240624985884a3d2a090c0710241054e2128152818b0314a4f4923a7f235cc6a841538072054a199c33315fa2a0c1988aa891e72ba40448a0c91ab3ecc7d59141084e44f23ebc1170342002401447ab89fa1eaa3cfca9d096e12a454d471d845a518233dc6870d2a110a31dc08915a917ae28a930e8b9f2e0c5b88ad31702135e2788d6a8707250c04d437ba672235218ec9891d9e278a18ac31d062a2d4a147d37b057506ee2e78a4b15420dec54b419b961a0e0a011c023033606eca7c824b840e07720ddc6470337066c0dd802304961e1c3f486dd0dbe1abc358882708f218ec3e692dd07b235fc147871c8497008c1258b4f057223cc19dc4af168d092e011879f040e066c0dd824b0676059c0b48d970a920f2219dc1bb0336092c011879f040e059426b833b14f619ec14f933908da037c2208c310bd619e421385b322611e7e26b819b00460a6c3c5843f0fae0ae4011819b0fae06ec12585b90f3d1f5e0b3820308f614e23cfc1bb09ae0cec6bf871d9e620fa479444d78336008c6ae847b02ce0ae40cd80231aba11ec0b381bb049629ec236829e864b006454842b9949a071e25d8b4e833706ec01181c702ce066c36e847d0f99066e3eb81c719ca4a04011820312f6066c1928f028337071c0cd87d70536008c101816911e606ec22082b8838f0a4c0cd81bb00461f5c14d81c70f0e1fa494686df08820a3c358893f1f89071e0dd819b0fae0a6c011833b0882037c2f581c707ea5252190c5b11835092623084992011066e01181bb0f1609240b382030a72066c011824902ce080c672928112f649c426b81250641135e01181bb0492080c0b4843f11e60ae66eb8fc48493008c0dd81651afe1f5c12487e9051e071a13fd3c1013d09260b281bb1afe0cec0e3cf3107de3c9a0ddc023004203fc3c381bb0b06071c3258bcb05361c7496e84792785071e2c188270c964f0c35785be8377008c07f878700420a4c2d487d70522192c5e5829b1a7a081c22080db25ba037c26b81bb0f3e23cc940816912f6071c15c952704fe059c0118787024a18dc6208261049205ba3cfc28f139a1acca3141bb9f522d0c5f18bf717de17ac6f4860b11e622f424b81bb17e1135e3c3829323b6103c2058681002e135c7e845eb96862f8c5fb8a6f17de17ac6f44327969a1e7c5a84249a4224c841248327049e090c6aa8efc920f283c5a1805f14dd23562849278904f11e46ae47d7a4e2008a07bc48701ee3e4231dc441087e0a6a249c5e10dfd0e4e2dc8baa83bb4ce42ff41cf81ea0aba088c5150e69008e0118393038e059408881dd0fae1b742c2928d1be618ec0e78021104e241c3be85d909250e4e31d83930535209e1c985ff02210e4e323811082df2d0459e8b3b11aa2cfa088c023264607743eb8df30046209c31d81670dba511c89581c7251a0e4c0e7811125020dcc0b786811fa21df45678b4b15962d0498d8b5082df07743eb86dd0d1a209c01181dd0fae18ec940928d02ce1b7423b944722560dcc8d984e9072604440808acf16962b2c5a4816f1245209e1c9829b0c77008c67a87d68c1b0fd47a343938046059c08f84490c2e0774011811102ce4a041c987d70dba4a343c287c322560ddc23f8cf515962d0459f837b29190e4e1c981dd004604440b392810b360a4413e87d71a321b7489586dd251a09641b991b308fe0084306847d0c751f5e08894e88c7723d4413459b84021f5a224c16508910e4e0118167023e2afa0eec1dd0c9603fc0118cd10726511c0e395270c750e4e672829b052a080431181691b5e0a1a0eec0232502073c17881ff03ba0ae432580ff1a7a33940e38167042a334421e80810c6d0c5e10a839283bb192c0118141248a4a5c14d41cf839e07740b442b784620a42088c02326460c5c14881110046059c69586dd049609f49468df305264a0415b829b288e071c94b912b1fa205041bb877d115a519c2548c28856f0c5c14881110046059c69586dd049609f49468df300424a043c287c322560ddc1e786b1115a519c254860d18510446011831705264a042cd8d2b004634640b3831704fe26540888165252e029c0a0813b024a11fc15782b7130909fe13f81650c7734f4547427f85220a6c672863a8223008c1498d2b062e34641488021250209fc140899502ca071c94b81ff014e050409d82b902220abc12489848223059c62881108c7718ec143431799b634aa15cc599179d0926908831704920ae4a954d3d998a1604a374d2b9a56008c0b38d3d181211d414f4d3d81fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15242aa88530c9211ac0cd4c29a99e2cc461484af0cf12eae0b2858723a217fc48c927d1be50cee0ff930d250a25ec53a80a102ca0cec053951f039e37225aecb3b16ba2d0a19dc33b03fe4b0c0508bab069e1e6c0ff8163075a0a24986928512f605942208b611b930afc59d4baba61a07fc0b1813b250a25ec9618a7506a62cec5a38bab09521e1c5a5433b83fe0d34961833b169d3106a218b4e97270fd41f48ee896c33244a2b8c408cef1b0c33b4b5d96822b2c92c8b4a96b32d645ab8b6316ba2d820cdcb9303360fac7b98ed7215e3bba5c9c3e907ea3d540158eb296ef2fc42578bf88ff7078407a8ecc8337463c8c3902711ba421a050c47f02ce11e423f8f0d033611e43e683470d0a1a4c36686d30daa0d3c5c9831308e611fc2c4866f03fe053c0b28a75250a3244429800f088e2ddc48d8fff1b92167c4f1855d1dda02843fd4b77a78e138c5ea895b809a1a7671f83f507d645220cdcb9308f211cc23f858903fe059434e82b505c60d24a8f8b770a7211048f288530e964b0c942800f06e6256c0cd4f0787d6462a6e4ce1120e6439480a8dc922a9066e00683db02ca17fc783819b095e30a2783c0cb1e0e3c4e8a6915b20ea04dc7da4f0787ea38fa34ecb930b121a74a1f847f03fe30244138f069e1b4f3449c4f0786a6336e09f8162972707fc99c868d16ef11fc0ff92c318112b362ff93af1a96455a3fdcb9316c22ddc3fd8b9c8143535c9358897106a02845668adf27a62b42050c0a116aa4d8c5b140a1a4b22dec66d80a0972f2e5c5c185e917352e4627b84fd17213c1611788fb23913c0e31e899082e7291c0b94ee19dc22b2a0a9c5cb02a523a65fd8aeb17c623a45f94eff96922d2c2778b5084cb0e6c804840d08160c141324ef998420bb2758ceed10f2109c5984e399e42108478e4daf9e9e3d2420f8eb081fb03f44c84b0f961e36ba65ed47114d1264671c899095ff2bfc5e04b05976e2f045dc87a1178d0336243850f019a03f423544d19dda21e4a678a4709a2065c5824b3f832e2b8a0b9cb3f16a22cf40b98b4e987f30fc1809222966f4e0459b8c96966736dc77c8ade9237246c9d58b1b166613cc5964b37a7022cdc27d8cbc9df313ec5cd4bcf9ff2091476845978b2e2f3c0c98ef89dfb165c80a4ef985863e6a2cbd0730586439208ac1b3235604542cb4b6d87362db262cc2d1229d246e48d8c589d9b01f47ce4db382fa3b324edc61f1b65099605f8264882701fc2094215842a276a0a1c66302853b8e0f2928696db1dfc5b6435f857a0d7a6d1c77d1b453b861c58b509d9f0dfc59f4ec98eee06c2753cbc715c613f45e048ef801e23ba70ac129022e00a20bbc1af02ee05f42354df3a5223a9a628c4f515e5269e2ec929b265521de0448b4286d30da43a848198f022062174ca09177237cc57142cd976e2f0c571887717750b1e1748e01058d0b2e1748e011f010b2628d85fe83eb07d416482cb134e3fb2165c2cd05963fca0fac1f51c2a41b416c8fea85a31d3462842c9859e0b24168901a9d8f1d34a524ead81ea0aaa62cd48318b1291e52394ce9d4f0044022932c9d0302ac0124c39a02a41cc16d9158810705e40414aff987213b427d8afe8b3f46e439b859e9caf114c4744e5585f2517a5aed2fd16b907360e683529a3335f42aa8d9e83d334640f490850ada420271cc3990555380616b82bd20ad05fe1cc817e99b70e1466d4b0b89022c2c23541bb837612ec0cd4cb79ea20b1478b47d7834a1f5a639c34f0b85316664984f5196d2da6155866b06e9251638f872512892c2ea4d848a8c5b1d0c3164b0996160dfca5048ff91fe2c22449c3971126143c0e04b1f84062da235bc78718e50376a3080dd0e39073635b8800835707540e681aa810f0fc4043436b85fe0c041b581d703c11dc658f8c5886131dc42d783090d912e7e1238efc95bb2e7c1c58adc9b8b0b647f84c5985ae3dcc12290ca963f0b5c12982471e09291e71c8c590582349481c824d20bd290e52384b70952290a2cfd2cf0472167c029843c96132c7c1c08b0899b70e2c5bd42e99dfe41446d7841905d20b1487141d183a227a262bc3d31be123fe1c5837f18ad030606088fe92b325448278750858f0b1c66d82c120be0fcc77042f98e9e0be24a6c0f5129908de01081b3224646ac09493b7046e25624c0ce011b891dee3bd898083831d340e0466d8cda058a400c80106a536ce1e98db29c73533c62c8d2a949735645254e2b98a2128a714d10508323e7a174c2e91f7137ce04488789ac33c5c6b090a69bd33d7412290c499b7336c7c94dafa0de4384162914286d707841b58c74828f051c1884d9383223f7268cc1e90af615c48bf4c59857a0b5c7918253221d313e7fd8eec88770aac4ab82ad01ea10eca2b437da7522e721bcc37d189e0e1c1bc8c5898673464a4c4a419b8647cc1a946318e9a29021bec37d1865129611191b9015a12943a686309ae745e47ee84192329350e0be84e29a7b395c69e4a418eaa1d745204c91a36e0abc09d816290b7324442d4d3d84762f24232893281f703ec8584d2b9de6427412690489a4b3bcc1608ee09a334b7c3154cfb99f60ab4a2b895699f70dd46f381d528ae073a672d45719f5216625288590eaa364a66dc41921212c2e59983811615334624381b5057d32467869099057a) (ReplayFast.packedGroup 6 0x204092829302ca4ce42ff844102ba0c4c07d896f1e0a290422984710a5103ee05c81ff0102057405082910aca4ce4010829302ca17fc22080fb0c421f343c3847d0a12162c35b8b3511f624fc0e685e481f7008414885ff024604941a980fb046218dc57d8b7703062f5413440fb8bfe52344e68c290ab902e604080b902ba059426880fb1972460207dc4d102ca17fc040812501720a4405d8a4108ee118423881ff02ca0be40e092ef06a603ec65f8b610d0103ee0408125014202e4520847108ee0574148856503824bbc0b288010e364aac07d948d188e0b2c968437f97b20dfc574449989322562268c0a10102049405c815d062607fc0b284d119720a4452082932476114c23884610e6a1374294c8f511d113764a985db082113460508081024a044c05c815d02ca0a44520856508ee11c4230873509ba1c6c51f84d1139a523226ec08102ba028409281130172118c14882710036290423b858b0c2211c439a8461062605943408d7d12362b3442d852884c72a3c13183ef07e22d62131c26308d33b9c1fa9080839b0a44138801b0aca05940e643d797aa533a1b6c26901660b5c73c431d8e9a1d54762934884c74d1465b83f521ad062677685ce817302e4040815d02ca008414885650312073638d807d1a0906260b280a1010204940ae80b903fe008414885650526044c22394cd0e6e2abc4a9863704620d4c0e6841129fe06220e6c4d909ba137c4ef848083131044131818882b749940ad40b9810205740b280db05220a4c2b28395050201f405c8bcb131a2cda05cc081024a05740ff82910aca036c1ca827100360a4c2a38113062602840b280b9068e07341ec8431063a25245ed85ff123207048db84eb16ba291c4c18bc0863b151ca46831d152e4b442348bd4863b0d9cab0826306da368c48d89cd0a3a3bb20e6c5490aa639c4a46853316d102e6040812502ba07fc148856501b60e54138801b00fa18dc1498547022602840b28353017210c41eb81cd16ce2ac42c283670f36291c4c441cd8a8e523418e81cd152e4b44234c50f11e90736138801b06ce098c0e6867b0b1502e61ec80b90aaa0d9c6b243958a8e0a1c557948484d334e47db4261832240aa0e8c1d11f863f842108fdc83a307448be842323490746213842522f103368ad903305b246a2040c165014207fc9618081019a17fc1a48291069a011c01085592a3e07441348261291a2b3c6148e9c83a302846f781ff008e00842ac806902c64b0c065866d08d204f60e8948c819b1a6417680cd091502060ff80a102c602041a780470042156403492c302ca032c2e1813d0bfe52346f78c090882375c0e8d21103a22a3a09ec081069e07fc9619339181102060ff80a1008e00842ac8163027e04ec942930d14ea4b0c1a98291027a0984140808116262f54a4686d507292c4e628868d0efa143c699413d82c604fc1a9802102764a1453a8047067619b409e86d50be61b3c36b8b13155e402209ed28506de04fc1a9813d261a188414388fd25de32be5ea948c98a34b8c66b4bb58476262c5b74bab8eaa1d2c2fd40b984624edc05c4b61873625ec07a8a3e814302840114b5585260782050c0df269a028205cc3d9017119de2b6867692bf257c84d85732139257e2b8856d0ad6427a47bcf211de20b147ba48e391c63ba2232c95f16b20fac5aa437183fe05941a18289075a11920cdcc0d18a22fd2050c19b024a11d423d8113024602840ff88f71aba1f34220853910a629043a6874b0e9e15241ec81650b86474439a80db05222d84400827d06e22d8e5ea869c96c32d8465f8680930735ac4c14b61826a2d8451f876491ef02840cd847b0246474439a80db024a11d408981ff02ca0a4c3b28b6911ee2d8451f8bb512362d8c5d54bb58b0621fc639946f0d012eae84a91a705ae45525b1c5a916c616a46208c09053e3bb251fc07d147d2da61898ea7178235ac25a8bb7069e2f1259bc9310b8504de09b8fdc91ef02840cd8125024611ec23a80df01b607fc149876523a21cd4010816510b6246c9e3818511ee111c42987c90b062cdc604834f0a664144213915a966f0a7c06248f78336048c8e8847b08ea02840ae873503fe0a4c42d891b11ee1be40b285a9166e2d8e1a78dc3255a14cc34085470d392cde62085b3166d1be69e391b304da1be42704b61a78e35942a6885296b350ac7b94b55a10e463c16290fa92bf0fa41fa8b9311c73c641628f5a826f42548d28137232919263b88dc51a5511963fd846519f511ae5aa8b6307122d620cdc0df03350cee5b48c90833711ac0ff8163261a04f4942897b258629d418980a102ca0cec0cd858318e651bc053887f0b8624c40e786810dc60afc12c8bc315c62edc0f3895f0ef20ea45da882d0de655844638bc7177e0e244718bb8867705942c385ff0bfa5154a0b93390bae32ba0cdc46b067607fc0b1813d261a4a144bd92c3014205940cd834f05120eb411c8b3118124ce422083db16c24c244ce419b82c604f409d930d250a25ec9618353166a066c2a38d190c921a720cdcb3502c604f4986928512f64b0c0a794cf0c9232440da85550a9a0f7c0cd88528c930afc1b98c4688d707fc1a692c318124c340ff928512f6058c19d81652a3e02845d582ed06920d3409e813b2586053c99c844107b62ddc6148d970e36)) (q (ReplayFast.packedGroup 6 0x25549e080811719046608c8081149a391408c8289167211046ae8b45168604a428a850915962d4412d8b4882330a240c283ad001e00341cb8081023209aca3b85e10ea215944f586b1088209e208cc119030a0034040818f0e090466009800f001a020415386b10d7a0462153c013001e003404082a7023247cc13c84711ab90a9e0208185075a0114006834b068a0a9c6e081b512e229d2153c345069601041448185259e0eb4022800f001a08141cb816503a6076c153896d06de25c436c85fb147e36241bd8d5c947f533c04089ab025211f49778b0921de26de25b8a7c92e302040b2942f0daa25c41dc844113562c3c7cc83f109b906161d68289008a0044007800d040a0e5c04089b703a6076c51f834b068a0a9c0a695770d6229d436a84711aba06144d54a7588ee1b6251fc013001e00340408a3e936f26dc2208013001e00340408a3f01023ef24dbc045010205944db85c3014e0d2c1a286d52a2646dc0c2889294ab020438249b78026003c0068081136e28fe08c8df113d3020453d49b7875a0a24006808106960d14a8982390e0a357423e8205072e02040b280db112604dc523411982320d5a4d5c0810a9d17465d085d11675269e7a98b7114aa0cac5ab425f8b96097a4d0c0671a2635e4a638dce8f57344c2118e0689e313c456c8b9b171611845c844f18f5613f42788b8f08c22e523d5cad515be11843d543b98b320ee2467c50908c2233c29c8755283d0c063a8830112ad260631f8fbe889b2ba422689f891c719947c8474187e21d0242cc5ff0a3211423fdc3d318b11d061f18f568d3f0c1411d41dd8c8e114488082090c8e07721b4c96911f909de8dc8bc903a6544a0f4c98107d20fd47ad41bb9726216477740f5827a03d406f8fc681eb03d409ec08104f103d608881bb067a0c4c06d80df0f1e0a24220820702ca0bb46728d3d01ea07a422082070102059406580b9055221e4a678b3101ee121c09e824901f609863a08bf8827b41ec4f48f97027903d617682890f1e05942208ce501b6081c07a82b306ba34f406f8f77056a032c13b804d1aba11b44d9836901720aa478988791662098417543698ff63d641b442618b9626847eb841f04c109de17681650882339406d820701ea0acc69e829d01be020434e80b905522cc44d38a7b11c611b412c849f0d3e26043868c1d176209dc5eb49a7989e43bc57c42a981020ae20ddc11101be02041ac82b505da0aa40dd948d02ca032c0dd899f8d3a013405c8f12837702040dd498d89ba094c73c4981a31e0fac7b9495f88c2246a4acc0211c29099e13582670bc2430a4a9cc491581129e75680f902f61bdc253837485470a8c42948ff9dde05547f8407d85fe01f40f048e39f9211b40e9849f0eaa0dd2449ca6709622ef242dcef11ec6332c788485987d6421a400c6b11a8d1faea298be886ff2b9c1bf8c468f9745541fa8f3e8927199c24987508ef72f8c3e58bf48ee713740aa8a3c8e8312ec53746b79d5601247904683a4b630ba33ec74f136d19b63a086c88c6f15dc97c94ea854f3ab48fc866b0ab60a9a310c5890da63f3c4d545e5a4be36a4129824d0fd634aa2c5c78125b9159634183de8a670fc41f78eee82eb05d4648452992363bb20c2d21119d2061226ece991b5d13462bb895e827335cca4b8138859710cc0ebc07f0596075a253c67d0ee6156c07c4371998e4952190cd7523e1016e0cd82bf064100a6109805b00510d9e59d8ecf15950c869558c4686132b0ca3742d180fe103a165c4df082101f603e8367284a31d2163c2d1094d04de07a81368103037c9a6808084c7073c77241ff85aa4fda0e7cd25057a0b5c791419b8a662f820c2d211196e0f8c471408181be020209bc1cf28ae2642040c081004502e66209443064102867c58ddf2039020605c834f072e0204089812302ba049405081ff02ca04dc6ae9339294e110423e84710b86008405b85ff0eca0b341b8948d030a39e4700900317862efc5dd8629178d06162e18b7716862ee414f8a46826f02e40b28c73026e02e41cb8081024604940ff81130142008405b8765069e0d0c0ae84d108c646dc0c2847d08e23fd414f819b04c6291c4bf4263858e2cea0cdcb43148e2ee20c2c0b9068602040ae84d108c646dc09b85e7072e048c09281ff0226028401080b70eca0eb4144834f0626059422394170bfe08ec06281850ef6098c3378f950d3e5234165830910f23bb40cb819b096a2bda184c981188235ca165cb4317f20c245fb426382ca17fc14480cb291a098c165900315fe35ca131c98b134e098c43c8a47167e3bb2131c1e904c62cea0c1c2f9112504de04080a1024a048c08980b909a205741cb8343069e0a2401083ad03fe02dc3b28463236e04dc2389289063a0a7c23e948d16d2291c7178adc826f044c0508165026e23d42f1807f1746216209bc1230042049405081ff02ca032c2238f8d291a13745da8477018a4a247f48637030a0c742188183123623fc09b44dd8e6a1204230891b234a216c8d3870d1879134605c834f18110b3626c88fa839b2fd425a8bf881f72d7c20f916e817302e422081ff01024ce4050812502ba0c4c0b285ff0522159407d85a901fe2f2c36a87cd1ab2073473c80b304d20b5c5e38bc30bd20b320e6c55d17c62fdc575899f17dd03ee05c81ff0142) (ReplayFast.packedGroup 6 0x472071d2cf01c643f226ac3eb21f9133e073910d08da4422265d4eb0f2e1f7c2a19410893312647b983ef1ea112661f883f522fd12064b49526889b1e8c44644498e9a25f2147c577051d111e3798732872b0e5439b44458b0621fa217c5250a4631f21fcd0c724110e760d8817912b103b607689a486ab0084222912285f31d743b182f91f2a5312125c03718a6392a0c1c513030507867908f150e1a3c8a093ca0900c62cea07bc1c31669019e07b80670c8e17fc978845081ef4404033c0230c8e17fc033857f01ee428c3588a550c8e092a07bc6470bfe0a4c07080db00ce1a5c05b80810a960d6407b8305129e35b409e40f785261a5c040868126722ad4683814b19c6078205bc06700460d2c05b8441027902de32382050bfe4ce411440678c8e019c2ff87290e4615fc2c28023024e0e5c144808106aa0d5c1ce80db01c202dc16485870a9a03da1cecdf1093247ca07bc0f715690d5605b80230afe161403386470bfe1ca409380db01c20b241cb854d255a25241b586b1057e020444942c9872e020408c8954824f02041ad8b0306a1019e01180670b0a161c0c2848a80cf019c0114115870a0072033c0810196037c03386470afe0d6c1a886b3129102de32385ff0592161c2c2848b07f20b2405b839d0c8e16142bf85510a960d540bd8ce3225e070417c8d4700460204148835b06b21a04093823102290d561fc82c9073a07e40d840678b0e16142bf839b00ce4f6ca0688eb15160d543d589a087f3037c1ce42c98c8e0b2205bc39d0c8e037c164839d0b0e161401181b3016e12021cec64710b10e4e6ae8450871f049c023437b89fe13ec60c436b86d603e21b7c77f0b021c7c2fa8633135e309a19bc63f19b10ca699084dd07d60fc48b0841f1f750a9e29c878b0895096e114881d089508a6224844682c3020414d401d82c228ec040822905362b2c194822915d2096c0b08a3b010227e41538af30ac202a457084cf15ee2bac1ce822915d20a9c5798d6b09d600741b78af10f422be43bf86f10ea21a3435789b124350ca61148ae902c228ec1948ae30f4e0cdc57b436f84522ba4153935715e50a9e1148ae904b6058451d808113f22a7c21f8af911422bb2114c161147608a467a8af68453058451d8acb096a2bcc54f8d5d294e2be42758af115d61da437284af15de08a457a85e929c222d446387130ce60dba114cacb02c228ec21f828b15da2b841fc810d15ca0d0c114425b82c228ec04082a713f105860b085fa833b0cd41d4416182c212c45774161833a2bd425d8af706f627e42208aed02c22b2c2d8828900ca2b2c57080b504b62b9419188be84b70d14114416189762bdc1bd89f915d6067457a844115da081c0a78ae903da0e3c5708161062626541c98df082c31de41d4825b10662be442e850b02c10e3e574844115da182c103801d073a02ec1c78995113d0e3e3c38df11a4616e41c9866706d6341c906437b833a247425d8af7033a01841bd8aeb15ea08241c780c71596008c2d8834506964bc45718aeb15ea2be42ff85e91ee2029c36a80f911ed0e3e030819d15ea07ac57080a901aa1edc45e890d25e22be21bdc0cb0895067625d8af70d621e1c0b289f903d6018421f8aed015606741bd8d5d0a722ba40e59513079648543d88857085e1cf438c8aca833b05944fc801d0ea206741cb8c8d15c22ba41e5838e86f7059404f8aeb087e007435887870eb6083c1bd944f0a9216dc4e88fb108f213721bdc6e309d605944fc843f15da2bac22984d515e20fe426589d510f5096e305890882c338d4578401d803a2bdc226801d15ee12d42578af315de096c0b08af484b7007457b86050eba530445e885d0c5227e412d8a3b06f612bc44c8d6884b718a44fc801d15ee1814a6088bd0f6e01840f5888b242a02a412d4629803a2bdc040844d897628ea00ec63d003a0204225801d0c46020431e8294854f018c565401d803a16a431e8af5054e2bcc3a7844d040e110496e93390c522bb2226c01d147618f44fc80610896027ca2d949308661374575401d8c7a2bd41538af30e9e1d74226861b15da1b7c36c83130cde4bbc00e444d92da187c57685490c7a2bd41538af30e9e1d7449e86df0db20c4c3378e71003b2be400e92dd1aba113200ec50915e20074575496d8e9e1d7449e8d4c854f24f429885fb14760a9c57a86130c2a12a44f38aef287e070a153c75d12da4f14153496d8a6217ec51d808113f207cc3028313069e227e574889f15950a9e29885fb1476181404089f903e60a9a44ccaef07964de2314c50915d62be43148af08bf712dc579437b95da0dec51d44cf896a2bca1bdd49d095e2bba1b7c97915c50a9e57c889915d5096e570862315d9063e2eb8e74830b357408c8205072e020406d80f312a9045e0408f9881e703f452a40b781fa0eb40108119040a0e5c040816501e611dc05b847508e236cc5858d5d1d92164c2a680171caa399447a8e1c81fb04640108117016e0eb41028397030a005c04a8179036207840a5818f06961ac4238849f08f611f436c942f086e03f44b8418f829602040958356830b04640108117016e0a2410284cf126a061409580811d1e0d5a0c2c205072e04640108117016e133c2b183ad02ca4894a8983d5088d037604081a901b904a608c80db040a0e5c04082a90696))) (q (q (ReplayFast.packedGroup 6 0x40c4077841b01f615dc20f8fdd05b63db401d817f020a442c10f82551dda4944783421f8aee0b6c06f803b043e08b63f287bf0ca2000a0bfc0ef08361c348aa40fb81de106c07d9094820b039432a8e0a81f703bc20b90811dde11ec0778ff1083e3e3c23c80fb0a9a42746cc88ff07d6421c236909301ce0414a1891d70f76115c430848d2025041623c909d08da424c32980e71b3200bc22b848d23e6117443587c123ae041415a818b055e0ab474b817f0459115e02182a300b201540d3899a81f7107c8f28f8e81df03bc7ea8427232a179c07d847b205603bc7ea8427232a179c07d908d0aee115c23c919b0cb702c446644558c7a1142077c45522de0fc47b040ed81de03b4116445588aa40ac8468475232211ec8ca847f23363d84018914d24164f64aaa4455a11a337c22a91950316196c9e6919a8cb71c2c16d88cd0fca1f8c3df88b1000612ec29f4455831611e4236919b2322453438684552119115e236919081631f8c45887e500760b6c32980b108ad19160408165273d04d609a89d6833f15dc0cf40dd8526037231bc57521ed0e56063839486d31d841b4453b8f0214ea319c16507e502660208099034a0a4c4b34237902a08da318cc4f299d18a615a8cd0828716040a144a580821f5a109c21309491896275871487330e646f345fb85262a722fac0210e5d095612a8dd48bbb293404089fa8ba7002ca8c45b7840e158628495088a771bc4a39426b8406142429c407980f209aa26ac01d10ee27ea1f9c06724f90e1625184a10b420f720f6c1ed070a1f144b043e787ce1de43b78c9487cf319c3b58c6a8497092c81283f11db5092e125858307e60f9ca77902887cf0fac76d424b87ce3b6a0cfc41f00da53ac0cf85c9083e092c27b8636899f15c442a88430fce229c3ec85b1241d127620f8b6a87e73b6c32583e787ea40d210ec931004502b6323821c80af0f4cabb4053844602b46de805300ae069a02ec05d130d0e1e0d9801c86ef2aa414d436f91422fea12cc519180908462c2836f128907c63418c3a82eb0d340fb811f1d0607c40ba938e83e3047cab5813b03ee3a0c1088cff21f207c408f956d069e0d34189817b03ee4f04148827d035e533c2758b0504b20e1c6b58c1884b32f942548be684230d3c040829b255a2cd408f956b02760d340fb8e8302f61e144c8837283e3047c986834f069a07dc1cc808103e24ab412c8211063509661f381f1823e55ac09d834f069a0c4c0fb8e8302f60e64040866f19fe4e3c4e68317168227ec5a881f10ede2384415882d2492231c1f9837713be096430c8617167219145a243f396a21b8c37e871709d61f3477f43e782f62cd41b94317869e0582140c64b0bba0c5c21b82810c490ede040835a86d7311481e431b8cce0daa147c1e303ce29b213ac1f51789090e04092250f1e1e2c14d422b8d5e1aec1ab42198eaa1d34499869e84171e241a2915e833b01940f687790b62500c0ce41818c62127a071c3130045022e2c294f528be277c61a406b8486333a025c0e32156418402582451e45012e03590f520c2012c888857704321f943d6808b0196037c7918f9f07ce012487e8561268a308c866408b80d643d404583e321f9022e10c87dd1086022c7cf906100d643d401f87e50f5a1f84454804b222215dc6d891050092308c21890cd0896189c903408ba0c201ac87a803f0096444410c87e5107e022c0068f2303024e94882418180d643d41f983e7221e0ee487e408b80d643d4830804b222215dc10c87e111521f744218ea1219a54f4882841721ee0604838406ba0c2012c888857704321f7c3ca87e111521f743f980e32156082c6fc8df500d63e7c06f92c90086443c2c8808b21fa013488283b70b921f6c115900700763a8486688db25061ba418d82750c4e17b42da828f08361da43509459113a196c15f8cd48637022c87e804d220a08643ee87f300d63e7c06f80431d424334941835d00de012c88885c923ca210c6fb8451089610a421b90710836101488684bf0a2e145429b853524ee0e0c24e8a7e845701ac7cf808b21fa013488280df20c2012c888857704321f8445487dd108611ec23a910d2212106c244920f030310a48f4408b80d63e7c96483e9221d01ae791906104321f7442180370fca1eb43f088a9009644442bb8db1220a013426a404b84321f943d687dd20c2191c0c0858724fa3c8c86680310096032c06f8f9f00d636fc0459007032243a2025c0e321563c8c02590610062191c2c3927d219a210c6ce8f9f089636fc214900707d643f40269105076e41c418d841d099d060632381811f3e087606f885919bd060687a821d0196060210ec3ef221e3c8c04282190fca1eb41f3856121fa390400b83b88303038c85590f5043a43348308f23009606041388702843b14ec88783f31e45086683085b7221e192c1158f9f29d644442bf85f50ba6437c830822b1f3e53ac8888037043a43d410c8dbf059e401a2e9d06104563e7ca7591110b6e443c3258df70ba517d693e90cc845716dc8879061259208ac87a45b7a0c2202479145619f3e41848828e290119038e79180e3221e192c071910f0ac2160c1f890f48ac3038c43f910e81c7418479180e304fa433413888090fba1fcc46d910507e60fb487a804d21f91546040809e8a870d14148411d8682) (ReplayFast.packedGroup 6 0xa02108c29304210606149818089030a4c240435585260d52180c29306011596149856480fb0a4c03e431b85260c6a42cc29311c5124e14984928c430a4c310483f85262d92416c2931d5920ae1498b36894b0a4c2524237852608da409c2931299200e1498a4a8fff0a4c54d41a78526069a3f7c29312c51f6e1498c7084930a4c12447d98526402a3ebc29318e90c9614983248f8b0a4c7ff45db8526176a3ddc29317551eae1498fce8f4f0a4c4f2479d85263e923cbc29320111e461498fac8edf0a4c7d14765852630da332c2930cc91ad614986b48ec70a4c4f5476185262a523afc29313bd1d6e1498bc88ea30a4c4b4473b852627422c9c2930b2514b6149852c80130a4c00447398526239a307c2930c1d1cce14989568e5f0a4c4a847198526253a38bc2930f211c5614988028e270a4c4a347038526250a374c29312811b96149893e8dbf0a4c8e446bb852624da350c29311e11a7e14989308acf0a4c2b345638526158a341c293125919b614989268ccf0a4c3b2465b85261d4232ac28b259d150e9c28461219115060f59324894f08cc148421d8526087222ec1e503ce2a640408a2088af19ec39a44458d624e1221dc78b04d50f2e2188a90876b1cac58a43b387660fac1f18f36876744dc1f88f38875b0eb480683b3202e4b247bc8ecb0766405c7f683ad201a0c8c80c83b529d6391c3258444876b0eb480687e111521f943d687dd10860c8c80c8fed006e15dc1f5900f009a36c480843b387ea3b2a1d8c0432a790eb61f88eca8737014449143978b0653ba1c1ca6f00ca2d0a1afc06701f10c8e765898107ea405a190c29100920a5203cc29300f10c26149804307050b262be803f05761f9441f83b28553150c11c42899ede0fd48d24137883e04da13bc431247903d60b285c301e9087e20f920e840b134c3da41ff810203d41cb839b06b105fe71c8f16826f17240369267115e1e72098c131032a064c7da41319b264552094c0e70641045e0f3854081f3175c90040a3876a028a079c303179103661c5801c816f2634025408b89f60072024c04901f2045a024c023022e1e2406d80f3016e022c1448397040a045c3c481650092036c1a28137057e02044499545135502de06f80db022e1e240798289072e08140b28049068a04dc04580d9252a02dc0408129003a17448238a668253037c06d81170f1203cc1cb816500920a241848b371796029c4ae81b30452143428c86fe81e7081416480f30261036610282bf01b20b2205bc12901160a241cb8205022e1e240b2804901b60d1409b8dc881170a241cb8205022e1e240b2804901b60d1409b80cb0daa05fc04580b70252177459d84b701422d2c1f783f5104e0c9c7a740b7822e1b5406f839702ca05fc04586cd0f12012406d8205016e16dc9e0882720120074164948d151e064451e80fd97720e2c5fd40b7822e1b541a2839702ca0a2410287890092036c09b8313010226ac05b8705096e03f453c85b1014105fe3468116826306141d841178512020408b8baf0976299208bc0490102045c60084bb14e1045e154817f022e02040b2813110ae22cca708ec317f24bc433c413182622fe471a94a7182104c698e83cb026202d43ff8225097629a46f88a7282ff059460d84bb0102059453c4117809208a207ec20501020e5c3af811901fa0b9c09740f986960eea05bc08102ca30545d68a7717a216c4032821f0fda1fbc9248813116e07fa024c0b708820204065802304f21c141a589ab009239142ee404980460eb41a58289040a0e5c1a28277022e036c06f8165009203e4a8e8879166211cc23c842702fe55da07cc0a70daa343c07c82be8093008c1d6834b051208141cb834504ee036c06f80490daa0364164862880935474a678879166236940248425057a40fa05bc441010205941cb9417123217fc4378783016e110c4a8824584f21ac438241178882045a079c51701e503661d68289040a0e5c1a293c10daa03cc15a8165057e0364960843a81b30364253421f8646089412b41ffa45a1cec91b41518e7219b2082c4430abe254439940fb8aee4f9c43540c180f6030420740ef80960134029cfcd07d63aea025c0ef082e107c0258fc3020a03ec2bb805308f63dfa029c05308f23f8a029c8cd016211b47ed404b81de105c025810501f6014c8bf815108fa408416a913e82a303bc20b804b00a645fc082815108fa40820a8c0fb01de105c025805322fe04142bb8f4d006208843f287bf02aa2af4073846f22e9014e0778417009603ec029902105b63d3466f818b227e49a43f287bf0459014e07784170096041407d847122ea194c7a6803102a244fa025c10501f615dc07785c9043e11e423d846d0496468c23c8f7302aa039c029913500964792029c2cf049e4fda025c0df0a92039c23c804b03fe4572025c4791ee6010c1228ea12196436c8ae80531b3e0d7c02542ad88da454a116c1550005087e082846d043e03ec12a8f6701be055416d822d0076482c8a942558aee196a10fc0fb020a11ec236902f1dae087c9349016843f194c3f188b12376405a082c0ef083603ec20b91790aee041423f91a71eda241493482d70e1a1f8c45894d108ea467a0bfc2df1dd90416077841b083e3f7420b9179020a4f348d3410581de106c818810502aa3db2082c0ef0836)) (q (ReplayFast.packedGroup 6 0x9b41168e77119a11ec6ad44058a461484abb8cb51fd20ffe25d8ab8849332c459385e9011232b40b28a2e840b08543da853b08c2321207dc1371c5a0cdc07c8d8107fe109c71b80fb1c6608142698dd3080a1f743f993fd06ba105c6f58c210dc237c421882290a6a092220bc0f91b020cdc09b8e2d07fe03ec71984271c6e10143f188b109a6149c29185210a5617a420b8cb3194614d49128441165e022451b441789a622fa202c8cd08e2353a07dc03708b203ec16b8e0e87ff0ffc7198459080a21aa1ffc3ff1c6e54dc44484058fce089c70743ff8e8e148c0de81c50e7e14842698183190e110421f8a2519124d3c5c0413781f20cdc20f8527080221444429537026e38dc45284591c66107c1f9c523042a14245f942158a461494290955718fd04de293840110a2229422c8843114e21543f387af083e17242b98747037a071439f8137042a0234a75934f0bd904de20f8527080221444429537114a116473b84751abe04dc70b404f8a4e1494027435f883e109471642a180da149c291841d21aa0a8219bc02b19fa00ac19b83eb1cb90cde01583371c8601347378cfd00da00ac19b8e4301f2149c29183f307fe2144452888508b239fc23a835f1acd0fce01583f51d2a160c01680f90a4610741e48e8d1b42359c236815505b604a473f435f854211b4746433780560b4e1f88cfc84db109ca9b422d9b2a08562368d908307149c29185252a9a31da058cdd300cf5524716402b84da00ac0c180f900ce02c410a8579117634a420a83ef1a5a18fc116896b1a1908b62918521107220f442188852a9208b428042158a46148468d8e37083a54cc42888850a0605660cb8e0e816303e40c1802b04da0d7c0ac80b1042a346c1f48e3d0c7e0fcc20b8d80842b0f8c058ce270162347a0acc06704da0564015818301f215b423882151c661164432884f2a920b4c6e942158a8a019c20280f9030600ac0ac826d0ada11c439d85a10162349c22c833710ca1c0442794072a920854688456d9a9e02c468445458c861ca42ff44058c6a515219bc0f90306194c22c8861118619dc4b98d2c84db00ac1af8e2d066e09b4726433786be00ac1f18e2c84db019c1f78e6b0c7e53ba0acc02b06be060c07c815904da0fbc716426d81f2060c1af802b02b215b413688bb080a1f8c19b440584da05642b688bb00da149c29188b10afe215420285451c1e0b6414c457f8ada22ec3f383379c1e089c6c042d38c8e49f2150c5230a421074a22426d82b20fbc68d41598a4a14840ac8d211a5a15fc31f833724fa51542ea82a11a221a7c36095491a2a21440ab8873097908b66888701189505660ac8e6b0c7e15fc19b94550baa0a8434f86c11c0a0b4c4578e1282b302c40368e3d0c7e15fc2938523162a0cdca2a87010b8e175415084050d821a7c4288dff11620b4c29f40b18af222ea015c0f900560d7c05881010a4a536c1168d9b0c7e0cdc58a82a10baa1a7c3be890b02ce05646bd82ef05a62a12116c2db119a191c3f188b10fba210c2c389ad0bfe49f4380853f0d820a8473595491bc102c62c383c91302358a015cdbf00560fd4664402b81f2060c1af91d10026003c006858729b6148c290802b016217641168d8b04da36522ecc5230a4233ac679826d883a553a116c2db193a1f943df826d1cce064c116426d8a461f743f188b11086149c03684050a8a0a62058cd211a1a330c64e87dd10860fb4aa48d1f1a22176493e826d0c021bcc35a402b81f2060c8e8856d08da00ac6868d270162330a015c3f5005502c60588c9c917f149c291852117fa10fc606402b805633c245dc4191b8e54ca457c5250a4206440ab84bd25ee000a2bdc57b0161105e01b841690131f9c44444179ba638b4707880911750aee3c3890a8307037c0c142598a46148412c41838c8e060c04285e719be17fc3a38523037a071439f85210a324c1c65992271469060e3238cc10bfe027c0c1829a81f30aec74f80f9015a34da07cc4171ce60aec74f80f90afe161c69a8b0c81f3105c73982bb01f23a7a20bc2bb1d3e148c20b8e491b7e092c6d388af083a3a442368e8501ae388a457c4171c920aec74f8dbf0496161c681802d2a662154428864724fa1ebc4528de327ae500474281932a6921be121809e901347ecaa446378a461484606445b8802470c31b42bb9b4e0aec724841787e2340a1fec41707f90aee68180310aee202469b92c91d36094c22d87dd0575116e9648e9b0a4e148c292884310c20fb4730804d1ce617241fe84050836001c748845b08da3a12404cd0310120fac730480990123a6c1cbc64b072d2026681852710121f7442183ed080239840268e7285db0bb4177834110dd222e3a388af1116319a457c52118ca1494630852318c61e2c467488b8a4231942928c610a46318c0e288d9144222bc54c888b117e31a246cc52718be14842208c64917f1e1c46748af8a46318c2928c610a423194101814112dd2286385852a913f3d747b58f691da63adc09b8f3c913b1a7ca974741823e24e2306c60d07de1d02306c60d07d60fa47a6460d8c1a459244cc00907b5114e22994ac91270024a17488d8cb61bc43cb487b8ea21d8208bc77511b2045a43bc02104210a4e1fa903281e70a4c07940f5852603d2082c293020903b614980ec90df0a4c54042818526) (q (ReplayFast.packedGroup 6 0x148c7bb8473184a02340278d571c26362c06b8e62811b148c6ca8d5f1c2e035c73b404f8542351419180911ab500d600080fb0056162423f8479011a192c43f802b1aae399c7098dbb006a06542138137110222243c987af009e50047268dd90b320a042dd408d883e023469d82a11b29000607d802b07f238dc2028e3d0b02192c43f8db5000238b420e829910a221344428845009e389c2cc85bb1b021b44365835f1c860564397845e8003000471b416b8c9600ac2c085bb0daa1b4436587a70a5d0006325802b0e8e06f40e2873f0042383c0cb81091c86109c09b8711111222143d787e7115600042f7934f29d63602084c5810bae042440386d102d61c7c35d440587ea33821fec74b0a85056629185210e02056428343f980560fe4721872b0bfe0fe43238e4287f303ec1fc8ce11b020fd471e83fd06bf38b41af808c87fb0b3410782290a6e14d41f586bb0a5a389a1fcc0fb0056149c23e846f1a9e38cc9eb8865109e100471684311c4e0fce1f58ce0811b149c2008843114e21543f387af0e8e06f40e2873f0aee53ac046934f241d0f1e2918525164a10bc0448a2c83fb2c8463b8089145106b6286817d03fa06b214cc41d2a6509b623f8e26826f148c29081970e22141a07dc02b01f6342409b847f1a35092623b802a845b11f401542278cb203aca1641098bae21dc22f40fb844e00ac29385250a4211e42398d291a4e039c9eb886b10c621943e08871109e0a6469084891a62330c0178155021212f41fa82b50d8234b443b8b6f255d03e62ea8682805703ec136802b1a6208b407c82491a4e11b469483f91a420a660268d1f07d6330a124c0fb04da092468480f9005634c429191f110c2230c72f8d16849303ec015826d1a6208b407c82491a4e194c23d84591a52218438588c30cee343c696426d845a09b4236829907ea08b4136846d05320fa4673822d04da11b401580f9009a33cc67583f919f90a6611692c9005603e474a8e8907f239ac0268e5907d633e2136c26d045a4b2407c852305320fd46b18e7b005e055409482db1b350a6667880f908b2218446180f90ca609b411692c919f2332414c82db199909b611692c9005603e413683c707e63a546cd845910d61f9c9348e1a8137026c0ae815f0e050fce11692c904da0fd41e3c0f90ca608b40158cf919fa1b0c22c8861118611ec2c78cf284db08b423a822d259200ac07c8cf11cfe39ec1f68e51009a11ec73183f91ced092623a822d84920fcc116802b01f20ff401983c7080a105c13695411cde10542044417845a0ff41248033078e0fcc202804100563a34102953d1ccd102607c8579241220f4442802b0a46148413685010e1e387a1fec0fb1a3603e40158e43045a38dc38583f30a4614841fe86510a090ff607c802b1c86092444487e707f91016116848a8493092467043f988363c2a124c22d19e600ac67e80f9049209b21f9c3f301be03ec66143f3845a03ec1f983f887fb550c6c0426d8af209b21f9c03307e50fe606f8d1a87e7037c1e3c0f90af203ec0158d311a5209b621083f92a6d08b629185250a4209b41f983fd1a9e08b40408ce102aa0f1c55c846115650f1e04085270a4611042848aac845b0f1c04f822c816301dc03a80b087fb11c41f9c0f9005609b47218e330ca6116443088c31c1e46ec6c043c781f200ac1368e431c1e1c3428b85230a4230342898c18866f0fc41f18cf919ce10c42cc82cd0a5909b613683f119d60fbc67c83e319ce10c41dc82cd045214dc004426d87e200ac67e8205049300fc666422d81f6089e09b8d1a840b0ff442593a4826f0fc466140fb81f20cdc07d8039084a49fc09b83f119e104de07d80f9066e15cc21288bb026e081411384711aad089e0c1843108e20f8c6a94205807215cc2129209107a221413688410fce36541138e16826f03e419b80fb007215cc2129209107a221413688410fce23346ca833701f610941f940fb845a03ec19b80f908da11d409b8d3b1abe09b444487e7044e0eb209bc0f9066e04dc07d822d08da11d41248205009a394c1f58cf2840b0cdc01580f90a4a1c2c213826d111222143f388ab119a46b41028d708493362c7338d5704da2024466422d81f604dc19b80f9045a398c22c886b10ca1f9c441826d1cce11ec6ab88cd1b1508b607d833701f21494290804d045a101420b822908120f1c63f84270492394c2428d0f09a5092629285210a22143c12443c7845225d4abb8fe9125e06041e38992882f013420b939d0e9a233a20bc02b0a76013419b80f90a4e149420b8c77193e109c2f485091936394c32584d387d23a2220bc525087e110420b84d3144628cc2f48a3089a71d1c0de81c50e7e14942698c8519021c2c284934f1cee3654a9c94ea89a7022459585e91651105e28681fd1bba1d2c29c44058a46149460187b5009a149c2918405082e134c7f48aac89a7148c026840509a6021421f84410a5611ec2508fe903a62a944fa87c701122912295c7470a4606f40e2873f1cee4f2c6ca8459157627d4435934f2aa5134e275842727962a9220bc4d31bb6105c8d6888704d9134e32984590942127c0e5874d0d7214e423d84d31a76354c01b8867009e352490b8d4089a7116443587e7119a361c1f58ccc882f39dc23d8d5b02aa33c2116c849108e1f9c452888508b2) (ReplayFast.packedGroup 6 0x604680010056013c9e68e26809f013c670804f00520004015802f07ea38f42cc8d8100e21b546ff82cf049e02b414080211c86374ca6487dd108605ac03340718056192c04c405984024b0a014c0010056016401493cd1a9d00a602c800100e20694014855101d500a600081a5005600a400081a501024c4a038c0590122000403a802100e201cc0d08009021d01ce02c8075010200049898071800200ac038807700e625ec36f912b08ee035c0768479016238cc0b38dea81db020429385230a4a14842718b25193228b4652843f0a723574653878118da10bc3518caa81af00ac23b80010a46149429081a90486350c6524075800202140158523037a035c03b807300ea03ac0d480950492138c23f80b11c5a374c42a87fd117e2fcc12c8a151826303c13988da81d7000403a8077005611dc477847f056a0b947198e2d1ba637ac0db8e0e81af00ac06b802988fe00ac23b80f91c660ad417282e71bd637fc0488001008203ac32c822710d6203415282f301da00a46da40f99546000206bc091000200842524091811a09b4015405980b2024204cc5810b3216ea02cc3f107de042406b803f011a0004015802119f2339c2cc80590772372c675820519fa190407d8ba701f1016600b805900aa026209bc059003201040d081a50fdd04261f88ccc81f721dc38f868281f319a42c0923101f2110a06bc0df0001023602783e307e5013e00093cd005500d600487628003000401a808d009e14dc1f78336811b04dc000808d01230fc4664408d81f600040488425009e035c21f84410119035e09b80010786060c241408d81f600040488425009e00d4225843101ae03ec0008091084a013c6ae888b026e14942178c81035a023458b40d79aba222c29181c50e7e4f2c6f88195154a3134512831f0781024601a804f000200ac04881090bae035c0a18e8907ca394c2188a91119e1a920a1c04f005600d42eb80d725b2000407d85230a4a108c0c98b19032a2c5a084c00107de3a52048c035000200ac16986410042042201ac0fb0122050c0ac9533108620e409b800112d600d469d41598122050c09b800101f6148c2908e671aae064c2818885107a25ac6c54091809e142407d8001031e013c00087470a4e148c0de81c50e7e31e421f8441191228941f783f12525013e29185210122000407d8c870846013c0c08158809f148c2908527012232842188525194a06fc00080fb005607f42379577009d07f61f18e52830302440df802b0a46148464383fb0285056629185210a4e02440c08ca0812302442908bf4812306fc07d85210122059455f40918a4e14845ff80fb00021094048802b03fa101c2188dd102b107f607d8001031f109420c802b1cde0ed41f78e6a8123024407d81bf02ca148410840918a4e14840488c7b0a42024464781bf163600ac0c7821509c24a943dd90ad03f9063e2908091037e2c6c01584070862063c0fe93af0a4a148463f89bd0056085434a91e303a60b1a048c02b0286063c0484211957e2fd2046c0fb0e8e064c0c88e53011a21a20fec13701f6359c0c98e8c837f04dc0d985110c6d060600080fb0a4614846438419084a39bc218815987c6397209bc18102b204dc01585250a4211f423b814309c2138c3aa81d3270a31fa0c0c159026e00ac291852108fa050c6434167a38a089a0acc0fb0a4e148c0ac80810486059c0c08a2b1646022463c418182b204dc015847d08ee423c1354167826e0004015843f030211f423b814302cd06060ac82430406020407d802b08ee0f1c944874d27c9056609b80010056148c23e84771aba050c0ac843f1116059c552842f191247cc0df831f1899059e29292f509c206543a581671901056609b802b08fa050c293852502b2065463b4159826e00ac23e81430a4e148c63c4143800203ec20c84231ccd04de1168137012200ac291852108ee050c0ac818103fa10c424f84a10eaa074c2728c8683fb08b409b8091005611dc0a181590302149c2908c7a837f1d1c0de83ef092d06062938523030210c463c8195919e1d341fe4181893e3b1c250415980021d1c29281591aba32042178c61278e059c3a587871bba320cab192d11135059e6ae852518c21d1c96c956325a20fbc43441598a4a148463f4143845a04dc04885250a42056463f878b0285056611681370122149c2918159087e1e2c4678c7882b300840158477045a04dc04880010786149c291852118f6321c2188407030216043064137845a00ac2c285d701ae11dc09b8641004205647158181039610c429c822882b3000407d85250a42050c63f842307de3a220a1c16501f6149c292843f25b207f209bc18f0055035e2c287250c8617e2048c00101f610942118e8c811b0f9400040359b2a0a846c54001806a00ac000847f01f6148c2398479011a358c6cd8e7b01ae386a046c02b08fe0fd41f48cc919ce01342ec404f8a4614846438cb5165a022451a808107fd00d601580010b1211fc2928521006a013c23991c708f2003c00980ff0d261b5436886cb0d0a1a340b387c50f4e4f1c40d81c3081e21fc0a18057061602346588cad17162c1c2f48c7e811b00ac413831517aa37ea027c5d7238e190400981bf1fde084201ac02b000211fc07d803508f2192c0278d671cde0a84746404f8056000423c847f01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4efc0278450864b3ae44c28f6e864742441298f6486170d341218e5a85631dfc1cd420d80420ac2079c1d301e5028e10680a2833b0cd40ce420583960c2a0ebc7a703ad03ee346820481db167407640eb81d603ea18ac1e308b9093e0b2824e861f04042cb402f805e247a132d3ef04c907b619581ec8617076c1aa42cb8f4e0b2a17dc0850c490bce0f287b885df020422842e581020d62169c22514350b3e1128a08858f13543c782b916f209ac2758b51169e1da44fd801d16920b1c1c5897916750b1e0b881e519ee3b8c19380ab087e2d1215bcfc129cd0ac633e86871de90aa652f85ad14c10a96032844a8543489400e42998d6223e2147d2730cf50a061ad83530406336a13fc6990fa900d62188229059a083c29b8535006909de53e84bb183d00ce0ae815f16a900b60198d0b1dce00b47c44275a55a186c30f881a84e7287c2548a1c84db186430a86171dee51fa12ccb83154e0cd4632424f8c32185ca1a424b97d2059450642498aee132a120c2ef0d8a1b7413a415782ae26fa116c1b31daa0072113c13f1d2d01e60ae815f00f10896044801c80eb142403a421d8b662fe210bc5f30045085610192c2832b14240ca42058efa0902046c08d004507f655b84a91589023607f864b0b0621fc1cb86d70daa02344c08853001e0f24a2d8bcb064208740fe84110a7a136c37c8e4e83fb087419085a9015e1cdc9e0844b01c2036c02485b700520a1c76f899d033629449b4846a83eb27c44fe408d8b06214c009800d03ea16646e593f5011a509a0fac8c91302160c4298013001e07f407f877d0d3e07d412086ef082107f64c0806523da11520fac765015e0ef499c8faf089500ae21c802a8383012c8d24029856a00a40fa41bfa31246841f68f6883434b3c776418f85aa0b5c125418395560d6a0c0cb6d13620d620bac325047d0526251849f029250ba0b5c0a901aa4acc9a1403f8086487201cc22511da1d1417d4033807200cc01f8ea481334d2404c81c0826f1c84393865a820b003400b82b70d59025e0fc934b0042025c1ce81b2813b2fd427e8bfa80cf080409f8cec80cb019402494cc80cb08a407f93c102ca1d5c3a7810528b603fc2ca91810452012406f86050b520204032801d051e3314189849717c63884033406582ca516c07f8595230208a406f808102ca2fdc53c8b4d00ca019e26e85b72951013e325813704fe019c1148165024202740208043112a027c3c28665009e551c5c3404f82ca048404e804100861e94011878500421a44366875f009e05ac15487370a7a3f643e2416b80461b34090878500421aac557816b052210f41a781db00e104de01086130c2a18e44f3406b867a3a3a033c64b0f0a05940338137037e05d402086d9079e1a34173847d013606940d093bf08aa08a421c8ea106362d5487c815d00d632ba09bc0210d5e04da0bac0212592479423f85490db204de0c181371b79019e325806723ca4f342a4954707a1019e32581d900461e1431e866502ca1e9404f81830cb61b6434981750a22019a0bac64b0f0a05943d281830db21a4c348863d0cb6027c912889503b2008c04281750fea0a2c1a794910e9243e493c818082eb192c3c281650f4a060c36c86930c7a027c91281d9004600840fe881b0fb205d40c741fd925232ba0e2c63d0cb506fe3d38276837b0fbc1fa8b9e836f06dc1f883ef1ee106de8be83f51e9d064e2998468831f1c141e98d84830309e40c093cd0d1a1e140c781650042180c3238193079e196c2218a5d07a217840de81db06ee0d2ca4681b70a9e0e045ee84b714d506f66e08b8d036e11bc87741b7936e30620c9c3cf0f0a00842d291b90caa29741a08cae83071d5435885648303192c029864b04f20604aa3854710f2024a0c0c1830c960594323802308e606046bf8eba8303060c2c4802104f21e140c7860308f2060402689a308fe3ddc360862707ea3a9475a8eb71d7a106c26081930c423aa426789b4832716342d28879012616d424689991145063e37486610c2e26ca029c9dd00a5060e3258a8e83033ae41fa8fdc82ff17dc3964177954212a425a8c8282d7196c40587c4810f021ca95409b8082026c38e4167825a0a520acc1650641050e171807d1b49043e902844e821310742138f62820b160435d85be81f71a5407cc0fb0efe146c22380f9261e501207cc51b01f61dfc2238a8713863c6c33182172692041407c868d021e1f5c0fb835b0211043e1718109894e0c3a07dc51b053603e633181fb0f060ebc17b82e326960ac2076c43707b103ae38f87250132183c2c2872f0bf9035e08f8ab481630f5411440998d321a343238099053602041ad802281331a3432387250cba505c28c81fb075e026435e83431569026635f8357023e4b0a048c27100361842047c35104661a02046c6b10acd01de0ae8022800300048e64075a8d62ee2039c751047d01c67de827880d708a421c86470f0a05943d28dcb074a0eac18d948d1f32023c6bf854f057a05fa033c48302ca1d5c3c2922308c2027c0bb83ab195d013e36687ab107e21f42d3402b870a0f6a014c31b057d000600083f1199a01c40338029000200ac29285210afa013c67c858100e633740ab864b10fe026466986c100d621d425e4073809e01c401588c919f101c61f7800080cf0234673804f87e2) (ReplayFast.packedGroup 6 0x1b2202cc02500b2048c1a4834f104e03fc32380a100ce0462091c343004233fc00f801902762c7a02cc34f00b23022012c0250692011c1a1834f0402048c4bf8853057e153464840258102090c04f802481df0d3c07f402584860d24145878d06860d3c10083130102053c00e812f057e0a740778d3d122605140a385dd167a0cdc5a481e502e2009402c8b46828f533c43c86490ee206441b5824d1d8105161a48343057e0d3c01085c1055e089c00f8019163d04be5e28b3b0ba2049c2d9929f252a4a8a091c62912fd046610e8b42822b2f1459d85d1024e16cc7804047808e010c100812325860a2c1a1800d0022003c3c68081013e1b9c08c8cff04ce43e408a87db0c96183208cc0470232010c100812325860d0c1a4834f0c52262208cc08110dd011e100812325860d3c0238a9f1811011e1a780ff0246011c10092c305160d0c006823900221e341a4834f01020464986934d181218f4163802905d1046610092c306920d0c1a7847919fe209c9a6801d02ee2624318837b02063bf208ac51b06490416145878d0686080407992211315040e7708b3a81df1ccc155824f1059034e0bb92891c1902de2f0891680cf090c0408d5d0a2a034c325828b087e18f416382430102357404f878f0a2a529c0338201250a058c02c875b027621646fe840b016e2cc2069c2430102357404f878f0a2a529c033820106424c3408192c30642034c07741038102188c0dc40ef850e164c3da8487147a09a45b785bd1cf20b5459d899d1661034e14182850b26121c5b7928500e502662b8836480c303bc7f0405f80c229e402f84b1180d005600a8095267d01860308c1b00be12bc6034061810228640308243003a2a7c60e87cd0a12303c04c81ef17d20d3c938406182c2305402f8c07095633d460d405f80be29e40408a1900c23054121801d153e065460e8c0f01a62fa404c81ee81a7018460a8195181e017c53c8a9f183a090c00e82032a2e306c96180811432079408081250fa22f0a030c05f14f214c4177405f865e017c9e080d280bf00740f18061183a017c5f487eb02062f4c18f8557182a04bc7048833105207bc27b85cd2602107c5fb410380c2307400e805f17d2382441988290296040c60d84450229040e0308c1d003a017c5f484b9067230540ca91f31cae303a02fc119062600740308c1d020a2f0c1c58103028a306c6ae804909d6286402f8bf6828b04145e1810300c2307400e8b11025f06546074119a4e2040a08ad1f308a6303a082c10324e20d2c0694103829e040c6f686b10d261e241a586da8207305400e8061183a053c5e1838b020612e460d814500460eb409781191432491c5fb4061803a01845e180d30efa1a3c0828be90696242a082cbc30d1e1df41cf8105182a0a644858c0f0626135a082d3610535034e25d8c1a80c30cbc00e81e325e24d845f48a19065604541d08061106607b43db9374819f1a6440c405f99ea2d3453c805f019d02661128bf681170b3c5dc407d8cf22fe2028c4eb0116034c02890ed035e14645a484ed1695014604580d30522014405d81f901020594138801b09d6026404b82f92696003400b810502de08c434081470c664c3c03e416f86a21e641ac410580a2037c27580510116025c0698099020a07e40d98815251e4dfc0b740518116034c14884eb05361dfc30c817f038e02640d98815224601443ff818106a205ba0c0c1810621071e0e380950045071e44a82910536186404c80510efe0ac40e387131e36270c1bb818106a2008a0c0c6a10c3209c400d830d0466060422b41c785220a6c30c877f0132196c376805104fe04aca7182b313860bf41bb417f89d60c9404540d389d6034c6ae817e81a7034c0bfc1c702fd034e069829b103a022a0bfc08b03924f045a7824302fd06be0fd817d035e240a0e4c08b03923bfa0d7c095035d07263738a63096e2e6a069c0d303922e6c04084b714c5072606981c789f22d2a069c08101164f045a780d302ff12ec53140d3811613cc9e08b4f0102034c25d8a5a81a74f045a78081032a12ec2578a588117022c59980d3010205fc27984ff06be12c451c417f81162ccc069808115be298c27a8b9506aa16dc2598b4e81a7022c59984eb01a62b7c279817f15ad034e0458b3309d613fc27a8355172a071c3e680d2838f13ac5a78a051aba2dec7438775096654045318831087622e45ce832706fa18aa0bfc17f147212fc258835e82ff12fc1af87cd095e2d3a069c4b114c5022e0458b4b09d6162c2758d5d09d60aec27a829b1692034c54f819514a612c45b940d383ce2d2454f819502fe27b452c80890a16072421f92e314ae0fdc05583cd01a610aa0bfcb490de200843c0850b0392119c0e3868d02fe1ce215dc08b15b20aec5a78a9f097628e215dc08b15b213aca8481cb25e22b441de89f70d1a2a7c51c893b00c212c456a82bb2a8a1ac4a898463062632e404687390abe1d4c69a8adb05f611321afcad5032a2b5a1aacb95032a2e3a109c54d0ab615548448212866f02a41458b3882bf02040af815d0bf505fe357817e864b047c78d956a8197037c9b0802301020d6c15a81650bfe0c940b285c30196267ca464325900a12ec61641a5932e1ed206bcb530649025606f953f035202540d28703023e04ac1ad83571aba052c06b4095812a)) (q (ReplayFast.packedGroup 6 0x1e7c3d081652912290c09c84ff07120adc4a94073816e04140118341011a006c358811b00e6544c6e08c5d2372257c7764073823602dc070810500460d040468b350092006c11480bd02ca074c039847508da257c77682130e360dd41764073aaee0a7c218931700e5046e05b80e101be008c03c801b011a059409a81d3036211b414f811a826b008c0468105016e0d0403c801b02ca544c8dc811b96624ebc25b811a816f038400d810501be008c1a0808d166a020404980b7233a04d46e084751df104d60e981b108f63dea05bc0230626012400d8105011a020404988010d6212340b2805f166a01e40a18135093e11b405b413583a608a4218849b262e04d428e85cf123617a414441438d6212346e08c5d016f13c414480b717bd04e600d808102ca17a42ab8952820b008c0248079011a006c040810502860edc0ff84750271050e082801b010211cc09cd1f31569041601180cb80920b9205bc05f0bd22e5c6b58b7a814f16b42d88b4e81231fa435981052785021e04684792a8901964c6802f80964db200dc0490522008c103801b2a12024200dc01b01be081c0b28049005e1a04319806501960dc40169361062611048ed85350a2e142409c80ff10562f2c05386cf016e1bfc249889306ba021c1949211076634044744139888214d406580650c1a024459a95450dc9032e06f820726c20c4c220801b02ca0124017868123b618cc032805f010202347d082b501221b043c395090db255149e085b708da1abc1ec81e9019616c452684b1168d032e02981bb0eb2194c8c888e9083e4682048c04900ca04e41df80ca805f081c0248441010216e4011802f2a120d646f88a7a805f081c0118081009201940a1808d1f420ad403c816500be088c048827d088216e4138853508f604e43608b03166a21ec3b082cd001a214c2b4936108da00bc02585b1064d00be0f4885b052600bc0df4143840e037c0118079010201240b2805f0446024422085b90036050c0a2882b041e0ca20a2c4410b7218320a1c0792a12170c05c81d0817701e401140658036081c05d804902ca0514340806508f254240118143028d0196220801b00920514103816501761a0404080230286051c3af8065016e2d5444c814b0721051e04083591ade29ea0a2c145040e020423c84732a120a7c53d4145888216e4032409194de2f8c0ce8b4280cb0414306401b84e2006c024808100ca024401141398092020403c813880cb019402484410102008c7d092ad00f20d6407a82e11a4627a2048c7570e9e1d744a5861d10360d6c344869b012104e607a835a826b2e6c25b84a914c6370c5c7412f81122c02093c5770441048e4c189e2823702043228a6e823316b403e40dd8c7210cc152408b80460d1406e8105011a18a41a580dd020a023467a8079009207d43c48a670c9612dc5e09415244a022c4ce809f1d7903c69ee81e10a7d03760118119069603c404a80dd013503c608c8105041601243258cf50d9e0d2c03c831308e202343c483210236489428488ef0f8a048c14e813526fe03c4311816d0292007409384dd141e2f345f88bef13e63a02091c0790d82049c01684dd02462ee2093c1f506da241a08dc64b0235048e0e782631e2a23947a241198c9604641a581850725046e0248450823349c41dd82f081e303c48fc89910cd625941ba411585aa0b6477941059192008a081c78b16f1033e9a486a0816346e411e87c2815f1e7c08d809783fa12dc4c7408f812a057c551407983ba0124040816500f2025c04780af0bfe1c8c0678182811f025c0b28633009201e434082910102023c2d1879d283902be0b28633009201e43409217012e0594319804900f21a0414880bb01c22d542ff82291fea1c641828c30812f0594319804900f21a041488081015e0d6418282330462025c6c480df1b721dbc4e08dbf0b8602e409c8e0c812f012404080af06b2025c065948a815f059403c80af0e62059403c80af0c660124340856f166902be3dd875e81430dfc379819a812f07e40b28633009201e43408291017617fca0b8519242e2d540bc817d0f5208a4057859f072a02c41828719012d01e603c8049299a08a203cc7570eba05942ff876f103101ce28e852880cf35ac56c405d850625ec039405983aa4cf2023c647004a047c100808102ba17ec1a48343069e0164023805d01fe44ac23f828b0c4e045403392ab151e064ca468367057a2cc417581531ac1019e23f801d08fa2a3ca4681971dda040a02ec28b06920d0c1a7823b020a2dba023c34904020a2c3c68343069e03bc03c8047237234f4232943b1789011e1a48047004a0804040815d00b203bc03c834f06861e3414580670042045405091b726fe03c409a81b50dee4afc19d861713660172050ca47169e1b0c1fa81cf1e8901e61a48025023e0204145878d06860d3c050811500f2363c39a937f08f62d641f88b0e81430d0c1458025047646e42a483c90c1901e608a8079148e18f409a4079969e040ca098b5080cf154c2a5855b047617d48db811523b205ca02cc025023e0804040815d06920a2c3c68343069e249403c87150ab654bc49491b7063a37f408a8a47169e0b1c7174025804a19bc145834906860d3c189808100b22f1459d8a09174217445d981270b66095c35387ed0fe2492446b88ed0e7a) (ReplayFast.packedGroup 6 0x489f90751e82055401e847922ba2374156403d81c6446c03c915b1e8241d4018914d22aa00f48ae82db0e1100f600093cd227d0006049907501c6446c03c915b009602741d68001007a4534869806f260645741e28d550102171441c846f05861dac3f9884322a6097c46d89b50992131c1b18825246d0276071911b0006025404d8cef20e900068aa90d301c6446c03c915b0096453470c803d078a20e441d8843115241c44da84c509861fcc03785750b921714137825f11b6182c38380b52382000445e88b310ba492440f931d04f64ee432b80a2812f04c41c3406d9b72124201bcfb5020241d48ad803712b60b2489f4037a9d61f8445487e50f5a1f744218577006e4534025819f00da17246d5838d0802087c2f8840303ca05c4305819927624702049c00313765232040c10f078901ce456807922b63d0401894cf08fe11d423d915d22a60a7c70887350e1601cc0478fb5084e151c8a4848f190901ce8ae807922b61c2c8a986530aee0ad433f88cb0fce049a02dc24b17da03440f991bf2661012616984b5157d0066507806316850046024834f02c201cc09d922100e600443c280190276007c0278021163e11e40468b3500b601241a692ad08f64c341a381b51b860d3c03c831309d60204114856510a610f42a5841101f6024c13980530246260c09781f0812707a434e82d7037501ce3c2805b00920d1c1a68f0280b7012423c808d00f2016c0394083844a014a039c049069a11e40398785011a2cd4041820308f60d1c1a782bf16764a141b9887b07ad020e0408049069a11e4039808d009e11ec7bb87852a3a11b41a7814f057e2cec1398063269a147425f956117aa004c7a281291e7901ce18b8049811a278200dc62d0ed9004e5ea83ac8007038c049808300e602ec04b80e30006006c5fa4003813a024c03980490176000c00d80131782008c1db877d01b6038433e80288027006c0018083013a02bc736809300e602ec0098081154623bc39a82690a7a272413c40af812601cc05d94f0813b024c04180730176025e6b584eb0e69024e039868d003604f2041c04900362f9c040804922f501ce04180730092000c04089a680e7012400180730336006c041801d013a1dea039c0930106012400d80811c1a2fec5fa877b1c3a13ac277807317e5024e07080df01060124001801b17aa4a3c2758afc8107008c049804900360204001835106262c1406f80bb00262324041836c8127025c06f80bb0026024c01740978102006c0b2805f0b622e32049c0810092000c1a8801b01072a4c1144035806a1832039c6b1040a4e12001c0830d32020c001801b02ca008c03c8049012e170c4e586f301261cd427592d100e5024e041802300f2059404b85c313961bcc1a086c10dae004c06f802d01261a5c73c80b309ba036c07083f1102623940c640978102006c01180df0126020c03c84490026025c0578065173102be01180790106112404b80f50e6a11c400d80d2812f351c04140938106008c03c8735006a024c040801b0046522c065409382ca008c03c80830e6a00d419080e1003608a4224877d1396351c1a082cb0de61204096408382ca017c04180030092006c6a58081291205949d7809317ce1de41d38831117253845cd8db7056d024ea448259170631942d88c328107000c00e808316a2024c0248bec8127020453e83351ad613ec5fd4083800600749998897106a38240248b4117c6007499988911172059402f85e929c1000e0b280030092020c1938003003602045cc802300f253ca041c083004601e4a7886990107025c0ac80af0006006c0408fe50126008c00980df071e01e424a80bd0626000c0fc801b0102020c09680c508621ddc0d884eb04d22f7a041c27d010608c411a831906b1020e1c780790ac61ddc04181b116aa00d42f982f4815f008c18980030036059402f8fe5015e2dd40838b88815f2d040b2805f1ad621b40288b7c812f037c0fc817b272d01ce4bb8bf48007008c06f80810036000c09581f925820124039807901c62054a7884eb1d3a1dea039c6931c19000e095807903f2062c15a801302ca01cc464837101be00b496080db0642025c51e8e790ee61ef400140979192004c0fc81652366176c8978b55042e2abc615407381be01e40fc82b50026019496091b30026059474589b9064241ec13882f502b62a2202dcb351391015e20f8f5e80270234011810500b64f3423c84730b1211fc3498853002606cc00d822904ea1b4c3af86e30d1a19bc024807303a6025cabb8057104210c427486fb12362f543e5409780920c4c05b40738092020400d9489062637040cd801b010202bc70e879f012e04e4521405b823604140408023009201cc1a886b3011a2cd4956818300f20c4c00d8165026a02dc6f8814b23e6317423a895f05123bb417e955100b630e44ce40b78036020470e80b7012d04d606f811b00460204024808d020a2cd4956807303060d4403c83130036059409a8e1d0f3e025c3d0814306060bfc5988879084e17a47768c4308f617920a1c01b010208a405e8023009201cc1a8808d020a2cd4956818301be038409a80971c3a0c4c3cf87a1023624d41bc869d0a8e533a09ad1f308ea11b40d9411b8102006c5c64073820a008c0468b3500f2272400d808100e61c1205bc0810036))) (q (q (ReplayFast.packedGroup 6 0x30cc3a286070c1231bc08b89c7138a19d4338921280b3035403b815d04060d3c02180e102da01645aa40e18486007403b834f062a2f8c3e684eb069a03541898101153e0f9c2ae8dad075103560928077020611ec02382430c962a7c2ae948c817703fc3064077840601dc0b440a9826a00ba004c26b0f0e1e2c121800927ea14241e592f525a200367c68000801309ac3c3878b0e961d9c121801d062a080c5f1800d002e002407080f102da061c189810125a20ea441987cf033213ac1e584e108ea170ca464039815203543d987b1102e492401c40698d1a02ec4e486ed0dde03dc0348b3481e72b1c1544037935200da015c1db0055037e2f384d0818f047c0af4095839603ca040c11f12010156097828c805701540154059818e037a01fc073004b047c012804f007d00961858325023e07dc012934d012a068c0048059027605041ef85490aaa2dbc8f28b8680b300949a6824304520c9421c81a6804b047c012803fa50a2762012c025048608a430b8121007d009608f802506a6090c1148617023e07dc09c89d9232e06ac0bc8059087a177c0408dfd1be22e9209cc13f048608a4192811f004a13340d341378c9a071209ac3f509b904c60938bf8825f191c0374037806e41ba096c1511fbd04ae32f86fb1e1d0306060866c8093012c7b883eb2319000e00180488253000c0fa412780060b4a010c02104e9048e00181668237000c108411980061352088c0030611030601080c0821f00842e9410b80060a9a083c00304b503de01080f6820b000c56940fb800623ca07cc0030dd503d6010891481e300842ac40eb800606e2071c0210385038601086a88193000c06440df80060a5a06dc00313f5034e0018a0081a3000c4ff40cf80062822065c003142d031600189ee817b000c50640b78006286a05ac003141502be0018a06815b000c50840a38006280a04fc003142502760018a0e811f000c51340718a2206ba036c19b000901060aa8ebe806305547524007800a00041298036800b01b400080411e6e00147a180790b0e3c944568ee5079215c41d6824102ae11cc0738f3c800b001475780071e7e01b4000856b00823cdc116847f1e8a1b0c38584751e7a194c772858f06c2232c4628f090fce22a4a7591dd299e3cec13e81a4800f010479b80070c4e01b40018ee508f611e422583ad1e8a233434e87dd108600c2003c00500823cdc03680011d5e001c20f8f3b009a38ea003c0411e6e01b400080070d8611e47a2400780e200147728eaf00da00041248bf900be01b4a6780411e6e00043268479000e1b64784827d043101c677280051d5e01b40008f25115a1b1c12440438006112a018c0051d5e10a42188030808301b41f78000800b00147728041075a0b6c7a293cd00e10106001809f000a0ad40568f43008601040d4808f023e54f479f8f251e76106c1994005800a02b47a1804300da0004001809f08a2146408c805e800b01b40218001000602543d280051c7e16342c885ab07ba3bec60f8bf9087e195460b890f17d50016313806d000a0004772857104361f7c3ca85b500e24f344e9407180da5232021c06d0002013c00183e91e72523403891e508a2010c2c49545277e36f41514071809e000ca468a8d08f23ec428b8dbd150501b607f864b00d3022c039403188023cea003c5a9000a3b94a6788ad000e0ad47a282c505b61b0c78a83ad05fa023c23d91b71d5e3cfc3278360800f16a4a67869d08e60b7a002c00100063b9445694cf0ae201e47a1809d00e2028c138827d1e1201b4003803b000a0eb43fc82e105ce22c47a286c301e1001e03c8f4324ca3abc2e580010ae208843ee87e50fe61efc12e88db000e01a479d947b0062062c08583ac80db01e47a18f37124201b479d403d875600f2051d2cf1c7d01c604e88ad00f2000477294cf04a2000c0518295299e3b940008251115a01e404e80a3048e4b3c0018a0917420a4405483ab008e03cc53381eb01aa1ec492492b1177610fc03840a39e86000c138827d1e124994757805f009e0a2c5e28a09176e1e8c1d1409d8b620002042c6ef0d2a1a343aa8c0900424de43fd822880170084377868b001624ac4ed822880d7008c323820d008e021403581370a2a0912035c085008e0274051809b0756059404a86470c960a2c6bf80af003a0bdc76a847f151e01aca46860d26721e6c0cb81a0815f1a5404a81650042191c28d80f91c6208dc2af40a38d1a021204ec699010b192c0428647013a203c2f58278813b191c6c781d902220a2c011835700d62ad204ac09502ca47d204ac02302ca027c04a89c31e36191c39a816501d61464a62804f1c621bc406792332692027434c828b01360c44967843d0451027632387351c621bcc0678d5102ca03ac027802105224c3c147809b86ae011c1a940978a2e0072049c0031afd0216023859a8103191c28d8e3080e7000c14d406f8006114201ec33d0eb500de77283f5011a000200cc00300310006a46803d00020214071911b00f241d40398036807b01bc1d6803d08f24572037c3ad0002021404b403d81c6446c03c915b08da454c12a90748003000c7da800107625232018c0950dd50006071911b00f2456c0018001227e3d0483a8577006200f41d6809508fe026c8ae82b505c2088423d90e70fc6455445888a0807b) (ReplayFast.packedGroup 6 0x537c75f82fd0d8655c45e24027806e192c0068647274e008c1898b4f00661b0c75f40038046011c00880810016002432580370c8e0fd40018060803f107c84f40118012008c023864b001a00dc3238785166a007c008804d0e821cb41fa806c803f192c00680370c8e02a2005c0090046011c325800d006e191c3c58b7900560a0400880a88013008c023864b00161e2c21f800916f2023414080110c19002e114863d0c9a008c023800d004a009c9869285087a007c01c8177001629042368647007a1cd44af403d8c961f2a01cc023004a1934023864b062600343238011166a02c439684e70071007e006863d004e4c3421e80230c7a1934023864b003d009e011863d0c9a011c32580270046009431e80470c960c4c006864708f611d41e480f5148215242a5843d02ee151c59a810f09c200e648d818880630c8c8cd40278c1a007ea46800b8046002c04d8351007e007a005c43f0046002c01f83470aba4b4471281768017192c21f802314de01ec70e8e0d096e2cd40058c570d2204ac62a401f80d2157200bc1550062010475b857b1199003e01b864701763bc2006c023001e005c1a6800d0c961e1421f8019848a373200bc00d0c2e003c21a84310f0a10fc18980370c8e005c00c806b008e0a2c1d58b8d0126153c2f1831b000a3e6435b8027096e032c5d68bd103d6007a013ccbd14fa43e406c401f826600e200cc00f001a10fc218801706a2009404788c1003200743138b4117c602f45f380fb09f601a4031805a8033007400c801f0952208c5f8401f80d2306200cc01d0e024cbc0368b4b00c6032a00bc3470fed003e006843f04f2003421f81cd001a009400e80470c9610fc00b8313006e191c00780191a3a046c60b85b300c1006605e8beb01f6018c2d98eba802f003432584310c19004e01b86471d61003e0288cba801b008c189800d07ee003c04e8bef003202ac0098a6f008e0d345f187d317f1004e04e8bef015615040f587b102d6215c5d4842d01d61cf49de8be2801f008c189800d07ee003c05680db002602bc9a1810d10be02d441a833d06820cfc05e80b7004e0312007c2290f16008c009801f001e005c325804f007a102ca7b854b0ec6214c306404f845200dc012808d010500f60498013003e01fc1148023001a0fdc01b8291007a380c00e822503ca21e4027401f84521e2c011800d081e10342a9855b0f4e0a441a5833d032a1afa009c2290f16008c8ed80370c32007c207840d0aa6152c2ef8059113a18341e481ad04d61424009401f8c3208a43c58023001a476c0078017003e030c32585b911fa18343cb922310a6152473e826b032a485c11f811d14f500360068022809f036c5a2816b167100ce028804f020a0224033400da3b60034019805d0c32393c14380bf0bbe103409b874d00f609ac114407b9f960d6a02ec291006700341fb83ab008e0a2c038863d008e01ac3c680330eaa379403d80a500ba23ec0c38d830126073c002407194ce2e845dd80cf025207ac0b5405d80d600cc3aa80471bca01ec052878d23b60dd4180805d081a0254064807112220afc7be8129000902560238de500d61e345aa8307014201c4488809481432d5401b814d0e2e465c04ac02914ce17447be89ce80f7103c168805d802e007c03d8d7716a900ce023878d006e1e5c3d3865b03ae103c107800f00f6240c3338013803a024c76a400d84da004c3c683ab0516086404a87a703ae0032009c26d23b600dc323829100260d6c1a887850d6609943e18c3f0f4e223410784db0dea038c5ea800523e60e0c1f088d51d26001c028401384da191c02e83532372004c03f88fb09b2137c0c3924d0f221f34a8c869f06fe00743e4837b1d25004e0098369040608a2009c291050600cc02e83530f0a46e41368037026e1e5c3d3888d2446083c37a80e317aa004c28f81b30f9a3a4c00e830f1d4d01761488283006e0c1417e8233068e028c00e81370142083ca7b84130de2136c37e805d0066004c1018a41061e2622051d24d03ee0172027c0d11ad6028a01bc04f087e00da027c10719bd00de02782790046009466f4001806e0014129800081773a9420f8eea814b1d7c6fe408f80d2066a046c02b04060854a7d407788f24f3402640598b7251e414340458ed216bc02287450e86234436440458ed218bc45b88b511a6231c096402b80ee01e40048045018e00ac23d8d0f009a015e1fa80571d723ad420d8ebc80af042402b8288809b012c03081c1083a4662015c07909ba0fc4054832911ea00b40ef802b014a03b2015c0790a6a080c238802b063606344648e79016603fc36088e4808b01dc0ae824301f22a7c0048059079211ec09280451a1e0134089854b1aba030403f8411030e2d8a02cc08d00f2080c04780590216035c21883f107d64c548b184271f75023e3e6803501ba1a7a02cc0352a5e0162046c2030e96177c5bc80599ab2200c006d56f16a90026092805901aa090c54f808f01c215740ca80090176023400640e1a94e023e54f805901aa090c00e8077062604041018bb901c203bc6ae878f1f1a11ec23e8043017603d424c843706362e14a46838b0582023c0318f1e81c300745f1831507ce15741d488330f9e03c40708c890fa23252078cc8b106e325a070c5ad07ce0c545f183a9106222e441788d32982)) (q (ReplayFast.packedGroup 5 0xce04580fe806314546ae80068003000403e402f8002017a016c00101e500ae0008122804f00044ce402580020c9a00fc00105b9006600080b88027000462d400f80022922006c0010085002e000806e801300045644007800201ca001c3210003002c01180250012192c00680370c8e003c3c5843f16f2023400f800100ca001c23c801900260122000c01f001e002c01582150c96008c012800900060d340238be3003a000458e8389095e321200fc00b153e003e0058023004a0024001833f008e192c00682290b3e533c00f8055001e4b4200fc00d0046000c005833f0452167c0128009069a011c0078be3003a2c741c484b519250066011800300160d340238c2c80270024325800d006e191c36180310026094c00f8f92802700dc32380411d7d0026011800300160d345a784af096a00245c18b7f002300ac10a40098016008c0128003069a011c3258313001a00dc32380a9002210fc019800900c20fd401340118016000c01b864b024a008c1a68b4f095e0094114808d042a014c31d80d28017000c00880130c9610fc01b86931a5e014c008864b0006004c0058693087e041caa38225018a12c404f40138c96000c00887850031004613c864d0016192c00680370c8e004491280a9001207a4024803d00a5004621f85b900160ae4007c64b001a00dc323806500262cc443c846d08f611e4025841f064636346f48255179d002e0058e0d0016000c32588df1c39002e1c1843f04c2000c011834b17c60c4c04e8bef00d20dba001c003001e002c035878d0706001407e82a11f31003e00580111aba10fc1458003001a00dc323809309ba003c002882708f6063c03a80708023002c325878d0006003401b86470126091413c86d900121372005c0030c96008c1ad83510f0a2c0c00580090046000c1a8835b0f0a192c581868d001611cc8f984791c3a0e0c800806c8017008c001835b0c961e141a88b030d1a003401b8647015229bc1c184b700da48945fa400988f2192c00680370c8e015c03b40038006002423f8023008e192c006802508e64a1423c84e30206002c0cd891b0f95002e00180090c8e1dfc0428edc8013192c00680370c8e002403280090c96191c6f7800d006e189c016860d151e064c0db800b00223d347b0845b0852023411440118c96183401181bd0b6646e41a38bf880170fc41fa8063093a45ba004c0230c9600dc0128119151d000e325800d006e191c004801100060194017888f0165000e01180470022020404d800b0012192c00680370c8e000c00793a7004e00e401f80310083107c7ba403f801a00dc3258647274e00f636181308073) (q (ReplayFast.packedGroup 4 0xc460f800506b600341c58381001e029c00f80150025003e006838b006203a407f8f710e22025c7b640098126008c1ad8005001a002c018802100120e2c408800e804303fc0058093005a00c4074832d1ee1006e36080188007000c00540158a2e005200bc673008900360178b3b019e005c0068bb7000603fc5e285af006203a403180271ee1005e5e0802914ce005c0068bb70f1200a45338bc1019e00bc01092cd112222e40f98069178e009c315801b0b5219bca8e84ad177900a60068bb719ea25fa010c97f178201a45e384f91771005e25c8bc4801b0e7c0034003a4e2005c0198039007a4f04104800d0ac2008466f807900061ed40544003955e000a010d1b90c19005e104800d011600842b0950927820d3c1a580390f1e11e47d88b350456005c3da8431073205d40154017841200e41a79509010e11e423d808b001a00f41a580790b3e00a400b83f5009500a659880291cd2063c06683f51de100a652784b116b5005e104800d069e00f4a84808b004200142b093c1069601e401c878f006200d423d847908da021c06f803f0052012c44f80370176039c08a80991952005a014c22f0052009a01fc99b1a7e0534088403580f200d466f84dc807b0d3c1c1834b006200149e080fd003900e61a28090806f3a8c768841f1db1) (ReplayFast.packedGroup 3 0x7000600245fc800900160014121812700122d3c0058005048600c401780b7003a00041794009805e002c0028243003a0024003800b000a003c00680110025003600683310f1e0e2c00b84eb16f1004e01884af1815003e005800512f2001a004c00b000a006c121803101fe009466f811901d23f82002c093004603fc0058005003200c403c80011ee1001600d80ff004601e47b880091ee6002c01880050e1a09da004c01b00120ad407f802300f20b9c1718f711dde3b5c78f85770076039411087e50f7e12ec55e4009801212ec04980230016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31738 : (runProg 6 (evenMask 217) (s31738,get4 s31738 0) p31738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h68 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,Z7099,(R u1 Z4 1)⟩,⟨(R u79 Z790 79),(R Z4778 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1894,(R (R Z5395 u22 22) u86 86),Z1894,Z1894⟩,⟨(R (R Z2804 u86 86) u102 102),Z6456,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,(R Z7254 u82 82),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),Z4968,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5804 u102 102),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z2991 u42 42),Z6668,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z459,Z4000,Z7608,Z459⟩,⟨Z1371,Z5111,Z1371,Z1371⟩,⟨(R Z2369 u42 42),(R Z6026 u68 68),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3177,(R Z6776 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4308 u22 22) u86 86),Z7768,(R u79 Z657 79)⟩,⟨Z1507,(R (R Z5280 u84 84) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2569 113),(R Z6195 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),Z6899,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z7134,(R u65 Z29 65)⟩,⟨(R Z889 u22 22),(R Z4850 u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1941,Z5443,Z1941,Z1941⟩,⟨(R u127 Z2850 127),(R Z6528 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3774,(R Z7296 u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨Z1247,Z5011,Z1247,Z1247⟩,⟨(R Z2237 u108 108),Z5828,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3019 63),Z6712,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z499,Z4080,Z7644,Z499⟩,⟨Z1401,Z5166,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6071,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3209,(R Z6816 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z702,Z4454,Z7840,Z702⟩,⟨(R Z1627 u24 24),(R (R Z5313 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6227 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3327,Z6972,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7180 u82 82),(R u65 Z66 65)⟩,⟨Z969,(R Z4912 u102 102),Z969,Z969⟩,⟨(R u104 Z2065 104),Z5577,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2898 88),Z6562,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3837,Z7359,(R u79 Z341 79)⟩,⟨Z1295,Z5051,Z1295,Z1295⟩,⟨Z2300,Z5891,Z2300,Z2300⟩,⟨Z3071,(R (R Z6731 u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z545 79),Z4136,(R Z7695 u94 94),(R u79 Z545 79)⟩,⟨Z1424,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1424,Z1424⟩,⟨(R u49 Z2512 49),Z6107,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3237 63),(R (R Z6836 u68 68) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4612 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5336 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6280,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3420,Z6997,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3697,(R Z7226 u82 82),(R u36 Z159 36)⟩,⟨Z1063,(R Z4935 u84 84),Z1063,Z1063⟩,⟨(R u106 Z2110 106),(R Z5719 u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2946 113),Z6599,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3874,(R Z7578 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,(R (R Z5073 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2342,(R Z5991 u68 68),Z2342,Z2342⟩,⟨(R Z3123 u108 108),(R (R Z6751 u68 68) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4262 u22 22) u86 86),Z7733,(R Z612 u68 68)⟩,⟨Z1465,(R Z5232 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2537 113),Z6156,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),(R Z6860 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4712,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R (R Z5362 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6339,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3491,Z7034,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3553,(R Z7107 u94 94),(R u1 Z15 1)⟩,⟨(R u79 Z794 79),(R (R Z4785 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1912,(R (R Z5406 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u63 Z2811 63),Z6482,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z262,Z3749,(R Z7264 u82 82),Z262⟩,⟨(R u88 Z1216 88),Z4975,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2187 106),(R Z5808 u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3001 106),Z6691,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z483 u42 42),Z4032,Z7622,(R Z483 u42 42)⟩,⟨Z1388,(R Z5129 u102 102),Z1388,Z1388⟩,⟨(R u106 Z2375 106),Z6031,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3192,(R (R Z6782 u68 68) u94 94),Z3192,Z3192⟩⟩,⟨⟨Z669,Z4348,Z7785,Z669⟩,⟨Z1516,(R Z5288 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R Z6202 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3297 127),(R Z6907 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7144,(R u65 Z34 65)⟩,⟨Z935,Z4877,Z935,Z935⟩,⟨Z1977,Z5519,Z1977,Z1977⟩,⟨(R Z2880 u40 40),Z6536,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3813,Z7324,(R u15 Z308 15)⟩,⟨Z1262,(R Z5027 u102 102),Z1262,Z1262⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5855,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3035 63),(R Z6716 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4098,Z7657,(R u106 Z503 106)⟩,⟨Z1405,Z5180,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6087,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3217,(R Z6820 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z715,Z4470,Z7852,Z715⟩,⟨(R Z1631 u24 24),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,(R Z6232 u82 82),Z2647,Z2647⟩,⟨Z3375,Z6980,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7187 u82 82),Z88⟩,⟨Z978,Z4918,Z978,Z978⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5606,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u88 Z2903 88),Z6567,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z349,Z3848,Z7395,Z349⟩,⟨Z1299,Z5055,Z1299,Z1299⟩,⟨Z2313,(R Z5959 u68 68),Z2313,Z2313⟩,⟨Z3093,(R Z6736 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),Z4176,(R Z7702 u94 94),(R u79 Z556 79)⟩,⟨Z1432,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1432,Z1432⟩,⟨(R u113 Z2525 113),Z6123,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),(R Z6840 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4620 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5340 u22 22) u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),Z6286,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z7001,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z194,Z3704,(R Z7235 u82 82),Z194⟩,⟨(R Z1071 u86 86),(R (R Z4939 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2116 106),(R Z5723 u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2955 113),Z6616,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3879,(R Z7587 u94 94),(R u1 Z424 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5077 u22 22) u86 86),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2347,(R Z5996 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3137 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R (R Z4278 u22 22) u86 86) u102 102),Z7740,(R (R Z616 u68 68) u108 108)⟩,⟨Z1491,(R Z5245 u84 84),Z1491,Z1491⟩,⟨Z2541,Z6164,Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R Z6872 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4724,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5370 u22 22) u86 86),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2767,Z6410,Z2767,Z2767⟩,⟨Z3498,(R Z7040 u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7120 u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4791 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z5410 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6496 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3761,(R Z7271 u82 82),(R Z272 u22 22)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4987,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u44 Z2192 44),(R Z5812 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u106 Z3005 106),Z6699,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z488,(R (R Z4058 u22 22) u86 86),Z7632,Z488⟩,⟨Z1393,Z5144,Z1393,Z1393⟩,⟨(R u106 Z2381 106),Z6043,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3197,(R Z6791 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z688,(R Z4388 u102 102),Z7805,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5303 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6211 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,(R Z6915 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,Z7167,(R u1 Z38 1)⟩,⟨Z960,Z4891,Z960,Z960⟩,⟨(R u104 Z2004 104),Z5536,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6546,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3823,Z7341,(R u15 Z317 15)⟩,⟨Z1286,Z5034,Z1286,Z1286⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5859,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3050 127),(R Z6721 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z4108,Z7682,Z512⟩,⟨Z1409,Z5188,Z1409,Z1409⟩,⟨Z2454,Z6095,Z2454,Z2454⟩,⟨(R Z3226 u94 94),(R Z6826 u68 68),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),Z4508,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1659,(R (R Z5326 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u36 Z2666 36),(R Z6250 u94 94),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3392,(R Z6986 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z113,Z3666,(R Z7215 u82 82),Z113⟩,⟨Z985,(R Z4924 u84 84),Z985,Z985⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5661,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u49 Z2917 49),Z6579,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3859,Z7431,(R (R Z376 u24 24) u40 40)⟩,⟨Z1303,(R Z5062 u84 84),Z1303,Z1303⟩,⟨Z2319,(R Z5966 u68 68),Z2319,Z2319⟩,⟨Z3108,(R Z6740 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z577,(R Z4206 u84 84),(R Z7711 u94 94),Z577⟩,⟨(R Z1441 u84 84),(R (R (R Z5207 u22 22) u84 84) u86 86),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2529 113),Z6132,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),(R Z6847 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4676,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R (R Z5348 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u49 Z2719 49),Z6310,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,Z7010,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3726,(R (R Z7240 u82 82) u94 94),(R u65 Z221 65)⟩,⟨Z1129,(R (R Z4944 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u106 Z2169 106),Z5749,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2969,Z6624,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z440 65),Z3883,Z7594,(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5083 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2352,(R Z6007 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3153 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4290 u22 22) u86 86),Z7746,(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),(R (R Z5259 u84 84) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2545 49),(R Z6175 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),(R Z6881 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4737,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R Z2778 u22 22),Z6440,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3512,(R Z7050 u82 82),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R Z7126 u94 94),(R u65 Z25 65)⟩,⟨(R Z885 u22 22),(R (R Z4796 u22 22) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1931,(R (R Z5414 u22 22) u86 86),Z1931,Z1931⟩,⟨(R u127 Z2841 127),(R Z6521 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3765,(R Z7289 u82 82),(R Z294 u86 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5003 u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2229,Z5823,Z2229,Z2229⟩,⟨(R u106 Z3010 106),Z6706,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4070,(R Z7639 u94 94),(R u106 Z495 106)⟩,⟨Z1397,(R Z5160 u102 102),Z1397,Z1397⟩,⟨Z2390,Z6062,Z2390,Z2390⟩,⟨Z3201,(R Z6809 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z694,Z4422,Z7815,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5308 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6222 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3323,Z6929,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7175 u82 82),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z4904 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5554 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2891 104),Z6556,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R Z7351 u94 94),(R u79 Z331 79)⟩,⟨Z1290,Z5047,Z1290,Z1290⟩,⟨(R u44 Z2261 44),Z5868,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3061 127),(R Z6727 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4120,(R Z7689 u94 94),(R u15 Z531 15)⟩,⟨Z1413,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1413,Z1413⟩,⟨(R Z2503 u108 108),(R Z6102 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3232 63),(R (R Z6830 u68 68) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4600 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5331 u22 22) u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,Z6262,Z2684,Z2684⟩,⟨Z3399,(R Z6991 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R Z7219 u82 82),(R u65 Z129 65)⟩,⟨Z1023,(R Z4931 u84 84),Z1023,Z1023⟩,⟨(R Z2104 u42 42),Z5704,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2932 49),Z6591,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3864,Z7458,(R u88 Z382 88)⟩,⟨Z1307,(R Z5069 u84 84),Z1307,Z1307⟩,⟨Z2330,(R Z5979 u68 68),Z2330,Z2330⟩,⟨(R Z3118 u108 108),(R Z6746 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4246 u84 84),(R Z7729 u94 94),(R u44 Z585 44)⟩,⟨(R Z1445 u84 84),(R Z5227 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2533 113),Z6140,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),(R Z6854 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4692,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R (R Z5352 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2733 113),Z6319,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3465,Z7015,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3735,(R (R Z7247 u82 82) u94 94),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R (R Z4949 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2179 106),(R Z5791 u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2987,Z6660,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z449 65),Z3976,Z7601,(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5087 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2362,(R Z6019 u68 68),Z2362,Z2362⟩,⟨(R u127 Z3164 127),(R Z6767 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4300 u22 22) u86 86),Z7763,(R u79 Z646 79)⟩,⟨Z1501,(R Z5266 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2549 49),(R Z6186 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),(R Z6890 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4752 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1873,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1873,Z1873⟩,⟨(R Z2800 u102 102),Z6447,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3522,Z7060,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,Z7101,(R u1 Z5 1)⟩,⟨(R u79 Z791 79),(R Z4780 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1896,(R (R Z5403 u22 22) u86 86),Z1896,Z1896⟩,⟨(R (R Z2805 u86 86) u102 102),Z6460,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3745,(R Z7255 u82 82),Z244⟩,⟨(R u88 Z1161 88),(R Z4970 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5805 u102 102),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2992,Z6670,Z2992,Z2992⟩⟩,⟨⟨Z471,(R Z4016 u102 102),Z7609,Z471⟩,⟨Z1375,Z5112,Z1375,Z1375⟩,⟨(R Z2370 u42 42),(R Z6027 u68 68),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3186,(R Z6777 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4310 u22 22) u86 86),Z7773,(R u79 Z658 79)⟩,⟨Z1510,(R (R Z5281 u84 84) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2570 113),(R Z6196 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),(R Z6901 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7135,(R u65 Z30 65)⟩,⟨Z917,(R Z4870 u102 102),Z917,Z917⟩,⟨Z1942,Z5463,Z1942,Z1942⟩,⟨(R u127 Z2852 127),(R Z6531 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3793,Z7304,(R (R Z299 u86 86) u102 102)⟩,⟨Z1248,(R Z5023 u102 102),Z1248,Z1248⟩,⟨(R Z2238 u108 108),Z5829,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3023 63),(R Z6713 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4086 u102 102),Z7648,(R u106 Z500 106)⟩,⟨Z1402,Z5167,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6072,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3211,(R Z6817 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z706,Z4456,Z7841,Z706⟩,⟨(R Z1628 u24 24),(R (R Z5314 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R Z6228 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3345,Z6974,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z7184 u82 82),(R u65 Z68 65)⟩,⟨Z972,Z4915,Z972,Z972⟩,⟨(R u104 Z2066 104),Z5581,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2899 104),Z6563,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3842,Z7367,(R u79 Z343 79)⟩,⟨Z1296,Z5052,Z1296,Z1296⟩,⟨Z2303,(R Z5955 u68 68),Z2303,Z2303⟩,⟨(R u44 Z3085 44),(R Z6732 u68 68),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4156 u102 102),(R Z7696 u94 94),(R u79 Z550 79)⟩,⟨Z1426,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1426,Z1426⟩,⟨(R u49 Z2514 49),Z6108,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),(R (R Z6837 u68 68) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4616 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R (R Z5337 u22 22) u86 86),Z1712,Z1712⟩,⟨(R (R Z2698 u84 84) u100 100),Z6282,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3434,Z6998,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3699,(R (R Z7227 u82 82) u94 94),(R u36 Z160 36)⟩,⟨Z1064,(R Z4936 u84 84),Z1064,Z1064⟩,⟨(R u106 Z2112 106),(R Z5720 u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2947 113),Z6607,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3875,(R Z7580 u94 94),Z406⟩,⟨Z1318,(R (R Z5074 u22 22) u86 86),Z1318,Z1318⟩,⟨Z2343,(R Z5992 u68 68),Z2343,Z2343⟩,⟨Z3124,(R (R Z6752 u68 68) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z4266 u22 22) u86 86),Z7737,(R (R Z613 u68 68) u108 108)⟩,⟨Z1470,(R Z5234 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2538 113),Z6159,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3261 127),(R Z6861 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4714,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2745 113),Z6347,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3493,Z7035,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,Z7117,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4786 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z5407 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6484,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3756,(R Z7268 u82 82),(R Z268 u22 22)⟩,⟨(R u88 Z1217 88),Z4977,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5809 u102 102),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3002,Z6692,Z3002,Z3002⟩⟩,⟨⟨(R Z484 u42 42),Z4036,Z7627,(R Z484 u42 42)⟩,⟨Z1389,Z5134,Z1389,Z1389⟩,⟨Z2377,(R Z6034 u82 82),Z2377,Z2377⟩,⟨Z3194,(R Z6783 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z671,Z4356,Z7791,Z671⟩,⟨Z1519,(R Z5299 u84 84),Z1519,Z1519⟩,⟨(R Z2593 u82 82),(R Z6203 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3298 127),(R Z6909 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7149,Z35⟩,⟨Z936,Z4878,Z936,Z936⟩,⟨(R Z1999 u40 40),Z5528,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6538,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3814,Z7331,(R u15 Z309 15)⟩,⟨Z1282,(R Z5028 u102 102),Z1282,Z1282⟩,⟨(R u44 Z2248 44),Z5856,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3037 63),(R Z6718 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4100,Z7663,(R u106 Z504 106)⟩,⟨Z1406,Z5182,Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6088,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,(R Z6821 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R Z718 u94 94),(R Z4480 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1649 88),(R (R Z5321 u22 22) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u36 Z2655 36),Z6234,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3376,(R Z6982 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R Z7189 u82 82),(R u1 Z91 1)⟩,⟨Z979,Z4920,Z979,Z979⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5607,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6568,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z353,Z3849,Z7396,Z353⟩,⟨Z1300,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1300,Z1300⟩,⟨Z2316,(R Z5960 u68 68),Z2316,Z2316⟩,⟨Z3099,(R (R Z6737 u68 68) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),Z4184,(R Z7706 u94 94),(R u79 Z557 79)⟩,⟨Z1433,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1433,Z1433⟩,⟨(R u113 Z2526 113),(R Z6128 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R Z6844 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4628,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5341 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6288,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3454,Z7003,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3706,(R Z7236 u82 82),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),(R (R Z4940 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,(R Z5724 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6619,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3880,Z7588,(R u1 Z426 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5079 u22 22) u86 86) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2348,(R Z5999 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R (R Z6756 u68 68) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R (R Z4280 u22 22) u86 86) u102 102),Z7742,(R (R Z617 u68 68) u108 108)⟩,⟨Z1492,(R Z5247 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2542 49),Z6168,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R Z6873 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4732,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5371 u22 22) u86 86),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R Z2775 u22 22),Z6411,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3500,(R Z7041 u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7122 u94 94),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4793 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R (R Z5411 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z6503 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3762,(R Z7280 u82 82),(R Z273 u22 22)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4989,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u44 Z2193 44),(R Z5813 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u106 Z3007 106),Z6700,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4060 u22 22) u86 86),(R Z7633 u94 94),(R u106 Z489 106)⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨Z2384,Z6054,Z2384,Z2384⟩,⟨Z3198,(R Z6806 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z689,Z4400,Z7806,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5304 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6212 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,(R Z6916 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7170,(R u1 Z39 1)⟩,⟨Z961,Z4893,Z961,Z961⟩,⟨(R u104 Z2006 104),Z5538,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2886,Z6547,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z318 15),Z3826,(R Z7345 u94 94),(R u15 Z318 15)⟩,⟨Z1287,Z5043,Z1287,Z1287⟩,⟨(R u44 Z2252 44),Z5863,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3051 127),(R Z6722 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4112,Z7685,(R u15 Z518 15)⟩,⟨Z1410,Z5189,Z1410,Z1410⟩,⟨(R Z2478 u40 40),Z6096,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3227 u94 94),(R Z6827 u68 68),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),Z4548,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5327 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2667 36),Z6254,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3394,(R Z6988 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R (R Z7216 u82 82) u94 94),(R u65 Z126 65)⟩,⟨Z986,(R Z4926 u84 84),Z986,Z986⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6587,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3860,(R Z7441 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R (R Z5064 u84 84) u102 102),Z1304,Z1304⟩,⟨Z2326,(R Z5967 u68 68),Z2326,Z2326⟩,⟨Z3110,(R Z6742 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z579,(R Z4232 u84 84),(R Z7720 u94 94),Z579⟩,⟨(R Z1442 u84 84),(R Z5222 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2530 113),Z6135,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R Z6848 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4680,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R (R Z5349 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2727 113),Z6311,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,Z7012,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3729,(R (R Z7244 u82 82) u94 94),(R u65 Z225 65)⟩,⟨Z1141,(R (R Z4946 u22 22) u86 86),Z1141,Z1141⟩,⟨(R u106 Z2170 106),Z5751,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2978,Z6627,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),Z3884,Z7595,(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5084 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2356,(R Z6015 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3154 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4292 u22 22) u86 86),Z7747,(R u15 Z630 15)⟩,⟨(R Z1496 u94 94),(R Z5262 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6176 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),(R Z6882 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4742 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1834 36),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2779 u22 22),Z6444,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3517,(R Z7052 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R Z7127 u94 94),(R u65 Z26 65)⟩,⟨(R Z886 u22 22),(R (R Z4797 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1932,(R (R Z5415 u22 22) u86 86),Z1932,Z1932⟩,⟨(R u127 Z2846 127),(R Z6523 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3769,(R Z7290 u82 82),(R Z295 u102 102)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5006,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2230,Z5825,Z2230,Z2230⟩,⟨(R u106 Z3011 106),Z6707,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z496,Z4072,(R Z7640 u94 94),Z496⟩,⟨Z1398,(R Z5161 u102 102),Z1398,Z1398⟩,⟨(R u106 Z2393 106),Z6063,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3202,(R Z6812 u68 68),Z3202,Z3202⟩⟩,⟨⟨Z695,Z4428,Z7816,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5309 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6223 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3324,(R Z6960 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7176 u82 82),(R u1 Z43 1)⟩,⟨(R Z965 u84 84),(R (R Z4905 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2013 104),(R Z5555 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2892 88),Z6558,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R Z7352 u94 94),(R u79 Z334 79)⟩,⟨Z1292,Z5048,Z1292,Z1292⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5869,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3062 127),(R Z6728 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4122 u84 84),(R Z7691 u94 94),(R u79 Z539 79)⟩,⟨Z1414,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1414,Z1414⟩,⟨(R u49 Z2509 49),(R Z6103 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),(R (R Z6831 u68 68) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4604 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5332 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2694 u100 100),Z6263,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3412,Z6992,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R Z7221 u82 82),(R u65 Z130 65)⟩,⟨Z1038,(R Z4932 u84 84),Z1038,Z1038⟩,⟨(R Z2105 u42 42),Z5705,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2935,Z6592,Z2935,Z2935⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3866,Z7487,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1308,(R Z5070 u84 84),Z1308,Z1308⟩,⟨Z2338,(R Z5982 u68 68),Z2338,Z2338⟩,⟨(R Z3120 u108 108),(R Z6747 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z586,(R (R Z4254 u22 22) u86 86),(R Z7730 u94 94),Z586⟩,⟨(R Z1446 u84 84),(R Z5229 u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2534 113),Z6147,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),(R Z6855 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),Z6327,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3467,Z7024,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3738,(R Z7248 u82 82),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R (R Z4950 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2180 106),(R Z5792 u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2988 u42 42),Z6663,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3986 u22 22) u86 86),Z7602,(R u65 Z450 65)⟩,⟨Z1366,(R Z5106 u102 102),Z1366,Z1366⟩,⟨Z2363,(R Z6020 u68 68),Z2363,Z2363⟩,⟨(R u127 Z3165 127),(R (R Z6768 u68 68) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4302 u22 22) u86 86),Z7764,(R u79 Z647 79)⟩,⟨Z1503,(R Z5267 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2550 49),(R Z6187 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z6891,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1879,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1879,Z1879⟩,⟨(R Z2801 u86 86),(R Z6451 u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3524,Z7065,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3542,Z7104,(R u1 Z6 1)⟩,⟨(R u79 Z792 79),(R Z4783 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,(R (R Z5404 u22 22) u86 86),Z1897,Z1897⟩,⟨Z2806,Z6463,Z2806,Z2806⟩⟩,⟨⟨Z247,Z3746,(R Z7256 u82 82),Z247⟩,⟨(R u88 Z1162 88),Z4973,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5806 u102 102),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z2994 106),Z6671,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4020,Z7611,(R Z481 u42 42)⟩,⟨Z1376,Z5114,Z1376,Z1376⟩,⟨(R Z2371 u42 42),(R Z6028 u68 68),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3190,(R Z6778 u68 68),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4312 u22 22) u86 86),Z7774,(R u79 Z659 79)⟩,⟨Z1512,(R (R Z5283 u84 84) u102 102),Z1512,Z1512⟩,⟨(R u113 Z2572 113),(R Z6198 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3295 127),(R Z6905 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7136,(R u65 Z31 65)⟩,⟨Z922,(R Z4871 u102 102),Z922,Z922⟩,⟨Z1943,Z5510,Z1943,Z1943⟩,⟨Z2855,Z6534,Z2855,Z2855⟩⟩,⟨⟨Z300,Z3794,(R Z7321 u94 94),Z300⟩,⟨Z1259,(R Z5024 u102 102),Z1259,Z1259⟩,⟨(R Z2240 u108 108),Z5853,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6714 u68 68) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4088 u102 102),Z7649,(R u106 Z501 106)⟩,⟨Z1403,Z5178,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6078,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,(R (R Z6818 u68 68) u94 94),Z3214,Z3214⟩⟩,⟨⟨Z708,Z4462,Z7849,Z708⟩,⟨Z1629,(R (R Z5315 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z6230 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,Z6978,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7185 u82 82),(R u65 Z70 65)⟩,⟨Z973,Z4916,Z973,Z973⟩,⟨(R u104 Z2076 104),Z5583,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2900 88),Z6564,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3845,Z7371,(R u79 Z344 79)⟩,⟨Z1297,Z5053,Z1297,Z1297⟩,⟨Z2304,(R Z5957 u68 68),Z2304,Z2304⟩,⟨(R u44 Z3087 44),(R Z6733 u68 68),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4168,(R Z7697 u94 94),(R u79 Z551 79)⟩,⟨Z1427,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1427,Z1427⟩,⟨(R u49 Z2518 49),Z6111,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),(R (R Z6838 u68 68) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4617 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1737 u42 42),(R (R Z5338 u22 22) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6283,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3437,Z6999,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3701,(R Z7228 u82 82),(R u36 Z161 36)⟩,⟨Z1065,(R (R Z4937 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u106 Z2113 106),(R Z5721 u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2952 113),Z6608,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R Z7584 u94 94),(R u1 Z414 1)⟩,⟨Z1324,(R (R Z5075 u22 22) u86 86),Z1324,Z1324⟩,⟨Z2344,(R Z5994 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4270 u22 22) u86 86),Z7738,(R Z614 u108 108)⟩,⟨Z1471,(R Z5236 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2539 113),Z6160,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3263 127),(R Z6862 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4716,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1821 36),(R (R Z5367 u22 22) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2750,Z6348,Z2750,Z2750⟩,⟨Z3495,Z7036,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R Z7118 u94 94),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4788 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z5408 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6494 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3758,(R Z7269 u82 82),(R Z270 u22 22)⟩,⟨(R u88 Z1218 88),Z4980,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,(R Z5810 u102 102),Z2189,Z2189⟩,⟨(R u106 Z3003 106),Z6695,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z485 u42 42),Z4044,Z7629,(R Z485 u42 42)⟩,⟨Z1390,Z5136,Z1390,Z1390⟩,⟨Z2378,(R Z6035 u82 82),Z2378,Z2378⟩,⟨Z3195,(R Z6784 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z679,Z4364,Z7794,Z679⟩,⟨Z1553,(R Z5301 u84 84),Z1553,Z1553⟩,⟨Z2594,(R Z6204 u82 82),Z2594,Z2594⟩,⟨(R u127 Z3299 127),(R Z6913 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7150,(R u1 Z36 1)⟩,⟨Z938,Z4889,Z938,Z938⟩,⟨(R Z2001 u40 40),Z5531,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6539,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3816,Z7333,(R u15 Z314 15)⟩,⟨Z1283,Z5031,Z1283,Z1283⟩,⟨(R u44 Z2249 44),Z5857,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3045 127),(R Z6719 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4104,Z7664,(R u106 Z505 106)⟩,⟨Z1407,Z5183,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6091,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,(R Z6823 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z719,Z4500,Z719,Z719⟩,⟨(R u88 Z1650 88),(R (R Z5323 u22 22) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u36 Z2664 36),Z6242,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3378,(R Z6983 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R (R Z7191 u82 82) u94 94),(R u1 Z92 1)⟩,⟨Z980,(R (R (R Z4921 u22 22) u84 84) u86 86),Z980,Z980⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5620 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6571,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3854,Z7422,(R Z374 u24 24)⟩,⟨Z1301,(R Z5059 u84 84),Z1301,Z1301⟩,⟨Z2317,(R (R Z5963 u68 68) u82 82),Z2317,Z2317⟩,⟨Z3101,(R Z6738 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z562,Z4188,(R Z7709 u94 94),Z562⟩,⟨Z1436,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1436,Z1436⟩,⟨(R u113 Z2527 113),Z6130,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),(R Z6845 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4636,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2712 49),Z6290,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3455,Z7006,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3719,(R Z7237 u82 82),(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),(R (R Z4941 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2167 106),Z5738,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2958 113),Z6620,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,Z7589,(R u65 Z434 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5080 u22 22) u86 86),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2350,(R Z6000 u68 68),Z2350,Z2350⟩,⟨(R u127 Z3151 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R (R Z4282 u22 22) u86 86),Z7744,Z618⟩,⟨Z1493,(R (R Z5249 u84 84) u102 102),Z1493,Z1493⟩,⟨(R u49 Z2543 49),(R Z6170 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),(R Z6878 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4734 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1828 36),(R (R Z5372 u22 22) u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2776 u22 22),Z6412,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3508,(R (R Z7042 u82 82) u94 94),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R Z7124 u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4794 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1929,(R (R Z5412 u22 22) u86 86),Z1929,Z1929⟩,⟨(R u127 Z2837 127),(R Z6504 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,Z3763,(R Z7287 u82 82),Z275⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4991,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2209,(R Z5815 u102 102),Z2209,Z2209⟩,⟨(R u106 Z3008 106),Z6703,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z491,Z4064,(R Z7635 u94 94),Z491⟩,⟨Z1395,Z5147,Z1395,Z1395⟩,⟨(R u106 Z2386 106),Z6055,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3199,(R (R Z6807 u68 68) u94 94),Z3199,Z3199⟩⟩,⟨⟨Z690,Z4408,Z7812,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5306 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6219 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,Z6919,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7171,(R u1 Z40 1)⟩,⟨Z962,Z4894,Z962,Z962⟩,⟨(R u104 Z2007 104),Z5540,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2888 104),Z6548,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3827,(R Z7349 u94 94),(R u15 Z320 15)⟩,⟨Z1288,Z5045,Z1288,Z1288⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5864,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3056 127),(R Z6723 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4114,Z7686,(R u15 Z519 15)⟩,⟨Z1411,Z5190,Z1411,Z1411⟩,⟨(R u104 Z2494 104),Z6098,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3228 u94 94),(R Z6828 u68 68),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4551,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5328 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,Z6255,Z2669,Z2669⟩,⟨Z3395,(R Z6989 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R Z7217 u82 82),(R u65 Z127 65)⟩,⟨Z990,(R (R Z4928 u84 84) u102 102),Z990,Z990⟩,⟨Z2096,(R Z5676 u102 102),Z2096,Z2096⟩,⟨(R u49 Z2921 49),Z6588,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3861,Z7444,(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,(R Z5067 u84 84),Z1305,Z1305⟩,⟨Z2327,(R Z5968 u68 68),Z2327,Z2327⟩,⟨Z3112,(R Z6744 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u44 Z580 44),(R Z4238 u84 84),(R Z7727 u94 94),(R u44 Z580 44)⟩,⟨Z1443,(R Z5224 u84 84),Z1443,Z1443⟩,⟨(R u113 Z2531 113),Z6136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R Z6850 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4684,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R (R Z5350 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z6312,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3462,Z7013,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3732,(R (R Z7245 u82 82) u94 94),(R u65 Z226 65)⟩,⟨Z1142,(R (R Z4947 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u106 Z2171 106),Z5752,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2980,Z6628,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z446 65),Z3885,Z7596,(R u65 Z446 65)⟩,⟨Z1345,(R (R Z5085 u22 22) u86 86),Z1345,Z1345⟩,⟨Z2357,(R Z6016 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3162 127),(R Z6764 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4294 u22 22) u86 86),Z7756,(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),(R Z5264 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6182 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),(R Z6883 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4746,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2781,Z6445,Z2781,Z2781⟩,⟨Z3519,Z7055,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,Z7128,(R u65 Z27 65)⟩,⟨(R Z887 u22 22),Z4820,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1933,(R (R Z5416 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u127 Z2847 127),(R Z6524 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3771,(R Z7291 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨Z1235,Z5008,Z1235,Z1235⟩,⟨Z2235,Z5826,Z2235,Z2235⟩,⟨Z3013,Z6708,Z3013,Z3013⟩⟩,⟨⟨Z497,Z4074,(R Z7642 u94 94),Z497⟩,⟨Z1399,(R Z5163 u102 102),Z1399,Z1399⟩,⟨(R Z2398 u102 102),Z6064,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3203,(R Z6814 u68 68),Z3203,Z3203⟩⟩,⟨⟨Z696,(R Z4436 u102 102),Z7817,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6224 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R (R Z7177 u82 82) u94 94),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z4909,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,(R Z5558 u102 102),Z2029,Z2029⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6559,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3831,Z7353,(R u79 Z335 79)⟩,⟨Z1293,Z5049,Z1293,Z1293⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5871,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u127 Z3063 127),(R Z6729 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4126 u22 22) u86 86),(R Z7693 u94 94),(R u79 Z543 79)⟩,⟨Z1421,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1421,Z1421⟩,⟨(R u49 Z2510 49),(R Z6104 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),(R (R Z6833 u68 68) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4606 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5334 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u84 84),Z6270,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3417,Z6993,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3686,(R Z7223 u82 82),(R Z139 u68 68)⟩,⟨(R Z1046 u22 22),(R Z4933 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2107 u42 42),Z5707,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2940 113),Z6595,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3868,(R Z7567 u94 94),(R u88 Z393 88)⟩,⟨Z1310,(R Z5071 u84 84),Z1310,Z1310⟩,⟨Z2339,(R Z5983 u68 68),Z2339,Z2339⟩,⟨(R Z3121 u108 108),(R (R Z6748 u68 68) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z594,(R (R Z4258 u22 22) u86 86),(R Z7731 u94 94),Z594⟩,⟨Z1447,(R Z5230 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6148,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),(R Z6857 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4704,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),(R (R Z5359 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z6328,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3488,Z7031,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3739,(R Z7249 u82 82),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R (R Z4951 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2181 106),(R Z5802 u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2989 u42 42),Z6664,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3988 u22 22) u86 86),Z7604,(R u65 Z452 65)⟩,⟨Z1369,Z5107,Z1369,Z1369⟩,⟨Z2364,(R Z6023 u68 68),Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R Z6769 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4304 u22 22) u86 86),Z7766,(R u79 Z648 79)⟩,⟨Z1504,(R (R Z5277 u84 84) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2551 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),Z6893,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4770 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1892,(R (R Z5392 u22 22) u86 86),Z1892,Z1892⟩,⟨(R (R Z2802 u86 86) u102 102),Z6454,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3525,(R Z7096 u94 94),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3543,Z7106,(R u1 Z12 1)⟩,⟨(R u79 Z793 79),(R (R Z4784 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,(R (R Z5405 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u63 Z2808 63),Z6478,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z256,Z3747,(R Z7262 u82 82),Z256⟩,⟨Z1181,Z4974,Z1181,Z1181⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5807 u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u106 Z2997 106),Z6672,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z482 u42 42),Z4028,Z7620,(R Z482 u42 42)⟩,⟨Z1377,Z5123,Z1377,Z1377⟩,⟨Z2372,Z6030,Z2372,Z2372⟩,⟨Z3191,(R Z6781 u68 68),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z660 79),(R Z4336 u102 102),Z7784,(R u79 Z660 79)⟩,⟨Z1513,(R (R Z5284 u84 84) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2573 113),(R Z6199 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3296 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z7142,(R u65 Z32 65)⟩,⟨Z934,(R Z4875 u102 102),Z934,Z934⟩,⟨Z1944,Z5515,Z1944,Z1944⟩,⟨Z2859,Z6535,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z3810,Z7322,(R u15 Z305 15)⟩,⟨Z1260,(R Z5025 u102 102),Z1260,Z1260⟩,⟨Z2241,Z5854,Z2241,Z2241⟩,⟨(R u63 Z3025 63),(R Z6715 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z502,Z4092,Z7650,Z502⟩,⟨Z1404,Z5179,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6079,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,(R Z6819 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z712,Z4464,Z7850,Z712⟩,⟨(R Z1630 u24 24),(R (R Z5316 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2645,(R Z6231 u82 82),Z2645,Z2645⟩,⟨Z3372,Z6979,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3647,(R Z7186 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z974,Z4917,Z974,Z974⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5587,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6566,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,Z7392,(R u79 Z346 79)⟩,⟨Z1298,Z5054,Z1298,Z1298⟩,⟨Z2312,(R Z5958 u68 68),Z2312,Z2312⟩,⟨(R u44 Z3091 44),(R Z6735 u68 68),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4172,(R Z7701 u94 94),(R u79 Z555 79)⟩,⟨Z1430,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1430,Z1430⟩,⟨(R u49 Z2524 49),Z6112,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3244 63),(R Z6839 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4619 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1758 106),(R (R Z5339 u22 22) u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2700,Z6284,Z2700,Z2700⟩,⟨Z3451,Z7000,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z162,Z3703,(R Z7234 u82 82),Z162⟩,⟨(R Z1070 u86 86),(R (R Z4938 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2115 106),(R Z5722 u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2953 113),Z6615,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R Z7585 u94 94),(R u1 Z415 1)⟩,⟨Z1330,(R (R Z5076 u22 22) u86 86),Z1330,Z1330⟩,⟨Z2345,(R Z5995 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4272 u22 22) u86 86),Z7739,(R (R Z615 u68 68) u108 108)⟩,⟨Z1490,(R Z5243 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6163,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R Z6871 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z761 15),Z4720,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1822 36),(R (R Z5369 u22 22) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2753,(R Z6408 u94 94),Z2753,Z2753⟩,⟨Z3496,(R Z7037 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7119 u94 94),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),(R (R Z5409 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2824 63),(R Z6495 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3759,(R Z7270 u82 82),(R Z271 u22 22)⟩,⟨(R u88 Z1228 88),Z4985,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2191 44),(R Z5811 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3004,Z6696,Z3004,Z3004⟩⟩,⟨⟨Z486,Z4052,Z7631,Z486⟩,⟨Z1392,(R Z5139 u102 102),Z1392,Z1392⟩,⟨(R u106 Z2380 106),Z6038,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3196,(R Z6790 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z685,Z4376,Z7795,Z685⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5302 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6210 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3300 127),(R Z6914 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7160,(R u1 Z37 1)⟩,⟨Z940,Z4890,Z940,Z940⟩,⟨(R Z2002 u40 40),(R Z5533 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6540,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3817,Z7340,(R u15 Z315 15)⟩,⟨Z1285,Z5032,Z1285,Z1285⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5858,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3049 127),(R (R Z6720 u68 68) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z506,Z4106,Z7665,Z506⟩,⟨Z1408,Z5184,Z1408,Z1408⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6092,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3225 u94 94),(R Z6825 u68 68),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),Z4506,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1655 u94 94),(R (R Z5325 u22 22) u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2665,Z6246,Z2665,Z2665⟩,⟨Z3380,(R Z6984 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R Z7199 u82 82),(R u1 Z104 1)⟩,⟨Z984,(R Z4923 u84 84),Z984,Z984⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5659,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2912,Z6572,Z2912,Z2912⟩⟩,⟨⟨(R Z375 u40 40),Z3858,(R Z7423 u94 94),(R Z375 u40 40)⟩,⟨Z1302,(R Z5061 u84 84),Z1302,Z1302⟩,⟨Z2318,(R (R Z5964 u68 68) u82 82),Z2318,Z2318⟩,⟨Z3106,(R Z6739 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z565,(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7710 u94 94),Z565⟩,⟨Z1439,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1439,Z1439⟩,⟨(R u113 Z2528 113),Z6131,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),(R Z6846 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4644,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,(R (R Z5346 u22 22) u86 86),Z1785,Z1785⟩,⟨(R u49 Z2717 49),Z6302,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,Z7007,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3724,(R (R Z7238 u82 82) u94 94),(R u1 Z213 1)⟩,⟨Z1075,(R (R (R Z4943 u22 22) u86 86) u102 102),Z1075,Z1075⟩,⟨(R u106 Z2168 106),Z5739,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2965,Z6623,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z3882,Z7593,(R u65 Z437 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5082 u22 22) u86 86),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2351,(R Z6006 u68 68),Z2351,Z2351⟩,⟨(R u127 Z3152 127),(R (R Z6761 u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4284 u22 22) u86 86),Z7745,(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),(R Z5257 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2544 49),(R Z6174 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),(R Z6879 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4735 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2777 u22 22),Z6436,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3510,(R Z7044 u82 82),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R Z7125 u94 94),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4795 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1930,(R (R Z5413 u22 22) u86 86),Z1930,Z1930⟩,⟨(R u127 Z2840 127),(R Z6519 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z284,Z3764,(R Z7288 u82 82),Z284⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5001,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2215,(R Z5816 u102 102),Z2215,Z2215⟩,⟨Z3009,Z6704,Z3009,Z3009⟩⟩,⟨⟨(R u106 Z492 106),Z4068,(R Z7637 u94 94),(R u106 Z492 106)⟩,⟨Z1396,(R Z5159 u102 102),Z1396,Z1396⟩,⟨(R u106 Z2387 106),(R Z6059 u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3200,(R Z6808 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z691,Z4420,Z7813,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5307 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6220 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3321,(R Z6921 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z7173 u82 82),(R u1 Z41 1)⟩,⟨Z963,Z4895,Z963,Z963⟩,⟨(R u104 Z2009 104),Z5541,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2889 88),Z6555,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3828,(R Z7350 u94 94),(R u79 Z328 79)⟩,⟨Z1289,Z5046,Z1289,Z1289⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5865,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3057 127),(R Z6725 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4116,(R Z7688 u94 94),(R u15 Z530 15)⟩,⟨Z1412,Z5192,Z1412,Z1412⟩,⟨(R u104 Z2495 104),Z6099,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3229 u94 94),(R (R Z6829 u68 68) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4592 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5329 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z6256,Z2678,Z2678⟩,⟨Z3397,(R Z6990 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R Z7218 u82 82),(R u65 Z128 65)⟩,⟨(R Z995 u24 24),(R Z4929 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2102,(R Z5679 u102 102),Z2102,Z2102⟩,⟨(R u49 Z2927 49),Z6590,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3862,Z7450,(R (R Z379 u24 24) u40 40)⟩,⟨Z1306,(R Z5068 u84 84),Z1306,Z1306⟩,⟨Z2329,(R Z5972 u68 68),Z2329,Z2329⟩,⟨Z3115,(R Z6745 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u44 Z581 44),(R Z4240 u84 84),(R Z7728 u94 94),(R u44 Z581 44)⟩,⟨(R Z1444 u84 84),(R (R Z5226 u84 84) u102 102),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2532 113),Z6139,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),(R Z6853 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4688,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,(R (R Z5351 u22 22) u86 86),Z1810,Z1810⟩,⟨(R u113 Z2732 113),Z6316,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,Z7014,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3733,(R (R Z7246 u82 82) u94 94),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),(R (R Z4948 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2172 106),(R Z5790 u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2986 u42 42),Z6659,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,Z7599,(R u65 Z447 65)⟩,⟨Z1363,(R (R Z5086 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2358,(R Z6018 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R Z6766 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4298 u22 22) u86 86),Z7757,(R u79 Z645 79)⟩,⟨Z1499,(R Z5265 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2548 49),(R Z6184 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),(R Z6884 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z785 79),(R Z4751 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1871,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1871,Z1871⟩,⟨Z2790,Z6446,Z2790,Z2790⟩,⟨Z3521,(R Z7057 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z7129,(R u65 Z28 65)⟩,⟨Z888,Z4822,Z888,Z888⟩,⟨Z1934,(R (R Z5417 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u127 Z2849 127),(R Z6527 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3773,(R Z7292 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨Z1236,Z5010,Z1236,Z1236⟩,⟨(R Z2236 u108 108),Z5827,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,Z6711,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z498 106),Z4076,Z7643,(R u106 Z498 106)⟩,⟨Z1400,(R Z5164 u102 102),Z1400,Z1400⟩,⟨Z2401,Z6067,Z2401,Z2401⟩,⟨Z3208,(R Z6815 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z697,Z4448,Z7837,Z697⟩,⟨Z1606,(R Z5312 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R Z6226 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3326,Z6970,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7178 u82 82),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z4910,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2064 104),Z5573,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2897 104),Z6560,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3832,Z7354,(R u79 Z340 79)⟩,⟨Z1294,Z5050,Z1294,Z1294⟩,⟨Z2295,(R Z5886 u82 82),Z2295,Z2295⟩,⟨Z3068,(R Z6730 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4128 u22 22) u86 86),(R Z7694 u94 94),(R u79 Z544 79)⟩,⟨Z1423,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1423,Z1423⟩,⟨(R u49 Z2511 49),Z6106,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3235 63),(R (R Z6835 u68 68) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4608 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5335 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6278,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3418,Z6995,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z158,Z3688,(R Z7224 u82 82),Z158⟩,⟨(R Z1048 u22 22),(R Z4934 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),(R Z5717 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2943 113),Z6596,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3873,Z7577,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1311,(R Z5072 u84 84),Z1311,Z1311⟩,⟨Z2341,(R Z5990 u68 68),Z2341,Z2341⟩,⟨(R Z3122 u108 108),(R (R Z6749 u68 68) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z603,(R (R Z4259 u22 22) u86 86),(R Z7732 u94 94),Z603⟩,⟨Z1452,(R Z5231 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2536 113),Z6155,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3258 127),(R Z6859 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4708,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R (R Z5361 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),Z6336,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3489,Z7032,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3741,(R Z7253 u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),Z4966,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2182 106),(R Z5803 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2990 u42 42),Z6667,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z455,Z3992,Z7606,Z455⟩,⟨Z1370,Z5110,Z1370,Z1370⟩,⟨Z2368,(R Z6024 u68 68),Z2368,Z2368⟩,⟨Z3175,(R Z6775 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4306 u22 22) u86 86),Z7767,(R u79 Z656 79)⟩,⟨Z1506,(R (R Z5279 u84 84) u102 102),Z1506,Z1506⟩,⟨(R u113 Z2568 113),(R Z6194 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),Z6898,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z789 79),(R Z4773 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1893,(R (R Z5393 u22 22) u86 86),Z1893,Z1893⟩,⟨(R (R Z2803 u86 86) u102 102),Z6455,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3536,Z7098,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31738 ok31738)
