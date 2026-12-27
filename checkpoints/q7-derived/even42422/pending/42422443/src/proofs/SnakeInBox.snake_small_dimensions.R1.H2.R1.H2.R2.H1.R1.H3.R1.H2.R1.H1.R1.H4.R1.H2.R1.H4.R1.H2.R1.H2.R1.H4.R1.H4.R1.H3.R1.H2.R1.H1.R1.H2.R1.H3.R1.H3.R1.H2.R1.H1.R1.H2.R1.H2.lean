import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s25854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870335869190202) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 9298086847040151207976) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222074355730) (lf 127552744357900) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315739) (lf 8117513246216660074546) (lf 16846315739) (lf 16846315739))) (node (node (lf 42333143965709) (lf 7822203192758487072784) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 1135009369000869946) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 127553281327124) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293449) (lf 1098999268511744092) (lf 3293449) (lf 3293449))) (node (node (lf 10182981046450943836164) (lf 837765192095219736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11511308769138242289688) (lf 108861047169036) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7852564517) (lf 1098976173398310948) (lf 7852564517) (lf 7852564517)) (lf 3162443)) (node (node (lf 8117414157133615939724) (lf 7822203199355556839452) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 127555697631288) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141303419314385) (lf 1098976173398310960) (lf 141303419314385) (lf 141303419314385)) (lf 95668450910254))) (node (node (node (lf 1204363) (lf 113262784872526) (lf 1204363) (lf 1204363)) (node (lf 10994736881380318601250) (lf 8855274920576303972398) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327135158293) (lf 882806691430072332) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 990900782021443640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301723143) (lf 7896071233846752313360) (lf 5301723143) (lf 5301723143)) (node (lf 12416606357) (lf 8043744292016778559552) (lf 12416606357) (lf 12416606357)) (node (lf 68725718491165) (lf 1044938477575569428) (lf 68725718491165) (lf 68725718491165)) (node (lf 3473693) (lf 1099005865984163914) (lf 3473693) (lf 3473693))) (node (node (lf 12282159239) (lf 1135007169977434136) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 107762072412180) (lf 138001394393259) (lf 138001394393259)) (node (lf 132506789388457) (lf 120959567364132) (lf 132506789388457) (lf 132506789388457)) (lf 3342675)) (node (node (lf 1564823) (lf 954848888547278876) (lf 1564823) (lf 1564823)) (node (lf 116561454579844) (lf 15570862175) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443662547) (lf 15570862128) (lf 16443662547) (lf 16443662547)) (lf 105564055535640))) (node (node (node (lf 1105927) (lf 864770297587499024) (lf 1105927) (lf 1105927)) (node (lf 1540236) (lf 9298113871936450363438) (lf 1540236) (lf 1540236)) (node (lf 990909030104334484) (lf 127556637523980) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007735) (lf 1098986073835339836) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 8855401004873196158992) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796951) (lf 981902372551442508) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 990906277163663380) (lf 778319) (lf 778319)) (lf 3211559)) (node (node (lf 14698127515) (lf 116553870311448) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656064114716) (lf 111057050353700) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68727060930661) (lf 107763279986726) (lf 68727060930661) (lf 68727060930661)) (lf 3178861)) (node (node (lf 1335331) (lf 7084333443002902364200) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212802) (lf 1098989367538212938) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104664576213) (lf 134154378182704) (lf 139104664576213) (lf 139104664576213)) (lf 138551552344088))) (node (node (node (lf 2885787659) (lf 6715371526736136437776) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 963870381587398710) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 712729) (lf 107762071928852) (lf 712729) (lf 712729)) (node (lf 8658067569) (lf 114362766884938) (lf 8658067569) (lf 8658067569))) (node (node (lf 10134659219) (lf 1080949679992307736) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1080980466855444564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 93461709930532) (lf 1990885) (lf 1990885)) (lf 3506487)) (node (node (lf 85837127537679366701088780) (lf 1080981565829988376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 945849386612178986) (lf 16980091037) (lf 16980091037)) (node (lf 16175194287) (lf 909820588183650346) (lf 16175194287) (lf 16175194287)) (lf 3424633)) (node (node (lf 56628540137479) (lf 864783492532666408) (lf 56628540137479) (lf 56628540137479)) (node (lf 114912858300559) (lf 134155988795487) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781975) (lf 1098986073164251186) (lf 16577781975) (lf 16577781975)) (lf 864786790463569966)))) (node (node (node (node (lf 548871) (lf 107215269232704) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 9298113868637915480104) (lf 3288670247) (lf 3288670247)) (node (lf 133605361377491) (lf 107761535156236) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 9003001997752602951730) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887797112474035109892) (lf 783705508053106704) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11289920813158002606098) (lf 927847081589702720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1126020867820241050) (lf 891810592686751764) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3375377) (lf 127556906434634) (lf 3375377) (lf 3375377))) (node (node (lf 14295408787) (lf 954858784151683096) (lf 14295408787) (lf 14295408787)) (node (lf 12953526441) (lf 990868890211549196) (lf 12953526441) (lf 12953526441)) (node (lf 134155989721284) (lf 127555697311780) (lf 134155989721284) (lf 134155989721284)) (lf 3375437)) (node (node (lf 270351) (lf 819740899189112860) (lf 270351) (lf 270351)) (node (lf 1153027620231151800) (lf 990895278490615868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153054011731804368) (lf 101162317971504) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 783715955024183312))) (node (node (node (lf 7158066364012550996100) (lf 981902379597906006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 7896071250339426730030) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045589) (lf 828739304498331660) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719069) (lf 909828287046959160) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745239183) (lf 9298023783451228373008) (lf 11745239183) (lf 11745239183)) (node (lf 16443138197) (lf 981890279936835648) (lf 16443138197) (lf 16443138197)) (node (lf 14832853205) (lf 945863683820109844) (lf 14832853205) (lf 14832853205)) (node (lf 3408159) (lf 134155989549172) (lf 3408159) (lf 3408159))) (node (node (lf 3825410069) (lf 981886979388424216) (lf 3825410069) (lf 3825410069)) (node (lf 7010609527555859234970) (lf 945837291984273428) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 131957033582760) (lf 15570960420) (lf 131957033582760) (lf 131957033582760)) (lf 3490139)) (node (node (lf 2214830105) (lf 1134992876326453276) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 134153572876383) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315731) (lf 115462009143344) (lf 16846315731) (lf 16846315731)) (lf 5100822552))) (node (node (node (lf 11208351879) (lf 963849490866044944) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060971) (lf 1080959576134516782) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098999269653250196) (lf 127557308612620) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105595) (lf 1098987173346967612) (lf 2105595) (lf 2105595))) (node (node (lf 87970662170764) (lf 1080943083460100112) (lf 87970662170764) (lf 87970662170764)) (node (lf 93694038668630720082395158) (lf 1080983764853276748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14765654176) (lf 1044950572203655188) (lf 14765654176) (lf 14765654176)) (lf 3326251)) (node (node (lf 14698111115) (lf 8053686296) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 15570821156) (lf 16980091067) (lf 16980091067)) (node (lf 13429788193594314408012) (lf 127554489286694) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3285391)) (node (node (lf 417827) (lf 8855220874082240544808) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 13959528543) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980549861) (lf 120953527566384) (lf 16980549861) (lf 16980549861)) (lf 963877533110681628))) (node (node (node (lf 9597722763) (lf 7600815242275805528080) (lf 9597722763) (lf 9597722763)) (node (lf 26941189333009) (lf 1135007169977614390) (lf 26941189333009) (lf 26941189333009)) (node (lf 8120868889) (lf 1098959680723779604) (lf 8120868889) (lf 8120868889)) (node (lf 8657969217) (lf 111063828627530) (lf 8657969217) (lf 8657969217))) (node (node (lf 12013723795) (lf 819747494782369816) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 981902374564741206) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 13287948324) (lf 1990887) (lf 1990887)) (lf 3391803)) (node (node (lf 121506572230805) (lf 1135039055815114776) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 13154902064) (lf 516151) (lf 516151)) (node (lf 16040911023) (lf 127556503552042) (lf 16040911023) (lf 16040911023)) (lf 3219847)) (node (node (lf 96218610196615) (lf 8043645199630836695080) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071971074416656526) (lf 6789068428839538032652) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8658034805) (lf 127556637835314) (lf 8658034805) (lf 8658034805)) (lf 954858789453594670)))) (node (node (node (node (lf 1138821) (lf 981891934036115520) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 1080956277599633448) (lf 3825541157) (lf 3825541157)) (node (lf 8929206032956583854226) (lf 945832893065068556) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727732019261) (lf 882808893406150712) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9731940485) (lf 819734305072136208) (lf 9731940485) (lf 9731940485)) (node (lf 16308953267) (lf 1080969471202000960) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294605) (lf 882806691966943252) (lf 51133398294605) (lf 51133398294605)) (node (lf 3522833) (lf 127558114394204) (lf 3522833) (lf 3522833))) (node (node (lf 954848892909928580) (lf 95665565057048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 105013292859412) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257863) (lf 13289160740) (lf 15638257863) (lf 15638257863)) (lf 3408207)) (node (node (lf 1319067) (lf 837755300651417628) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 111063828521034) (lf 1597507) (lf 1597507)) (node (lf 8255348851) (lf 127555965780016) (lf 8255348851) (lf 8255348851)) (lf 1080971122617221136))) (node (node (node (lf 303109) (lf 119859854639194) (lf 303109) (lf 303109)) (node (lf 15771984011) (lf 927837185985052718) (lf 15771984011) (lf 15771984011)) (node (lf 134704470319301) (lf 114362363772940) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609606975676) (lf 990893080339775544) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11745222791) (lf 1080943082922934288) (lf 11745222791) (lf 11745222791)) (node (lf 16443220117) (lf 1135012667536113728) (lf 16443220117) (lf 16443220117)) (node (lf 121510733455517) (lf 1098986071150985236) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522847) (lf 1099005866521034834) (lf 3522847) (lf 3522847))) (node (node (lf 1269787) (lf 927847081589604376) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 105013293449236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 115455969345572) (lf 7315742763) (lf 7315742763)) (lf 3277149)) (node (node (lf 4362346521) (lf 8043744272225569259548) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575395639430) (lf 13288439903) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007157) (lf 134153707094064) (lf 2007157) (lf 2007157)) (lf 116561319460888))) (node (node (node (lf 13356032135) (lf 1134986279256260624) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 837769591349788726) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 990868891083964428) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 127555966173244) (lf 2056439) (lf 2056439))) (node (node (lf 114359947894924) (lf 783712100156669976) (lf 114359947894924) (lf 114359947894924)) (node (lf 101717107957927) (lf 8043735292514105196622) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 1099005862360285204) (lf 843877) (lf 843877)) (lf 3244337)) (node (node (lf 33537051025429) (lf 981897974504865816) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581245) (lf 860285396503117862) (lf 1581245) (lf 1581245)) (node (lf 7584211051) (lf 114362363985958) (lf 7584211051) (lf 7584211051)) (lf 3482023)) (node (node (lf 1315073083908046852) (lf 7822239234749645635624) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1495245658989871116) (lf 127557442461778) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 2023543) (lf 134148204101680) (lf 2023543) (lf 2023543)) (lf 864783498371137576))) (node (node (node (lf 11476787339) (lf 8855193839290336739344) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 864793388137316410) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626206978123) (lf 765693303735009300) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105585) (lf 15570960580) (lf 2105585) (lf 2105585))) (node (node (lf 14161436819) (lf 927833887449874456) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 1135026961187274842) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 120952453464100) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 121506840682637) (lf 7084306414808068325404) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 115461539381296) (lf 1564855) (lf 1564855)) (node (lf 62129856946225) (lf 1044946175633473578) (lf 62129856946225) (lf 62129856946225)) (lf 3473789)) (node (node (lf 127004935774343) (lf 927833887450169384) (lf 127004935774343) (lf 127004935774343)) (node (lf 16174948497) (lf 666609717912698892) (lf 16174948497) (lf 16174948497)) (node (lf 8389615707) (lf 8117477217419641045042) (lf 8389615707) (lf 8389615707)) (lf 1080959579020197934)))) (node (node (node (node (lf 1138823) (lf 107215269593152) (lf 1138823) (lf 1138823)) (node (lf 127555698237606) (lf 8855256906177794457646) (lf 127555698237606) (lf 127555698237606)) (node (lf 7852433491) (lf 882803392895139852) (lf 7852433491) (lf 7852433491)) (node (lf 68727329366077) (lf 990899682509815864) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1171471) (lf 837748703581650960) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 927847084408291392) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605853) (lf 8117396136133673811988) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326229) (lf 990906280787542090) (lf 3326229) (lf 3326229))) (node (node (lf 3691175943) (lf 100060658843672) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550665754) (lf 81370236190740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781959) (lf 15570862116) (lf 16577781959) (lf 16577781959)) (lf 3162451)) (node (node (lf 1269911) (lf 8855301932278463594524) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 120959433957468) (lf 1630403) (lf 1630403)) (node (lf 8255332403) (lf 111063828348976) (lf 8255332403) (lf 8255332403)) (lf 95668450738200))) (node (node (node (lf 10000375941) (lf 756683904919994384) (lf 10000375941) (lf 10000375941)) (node (lf 1540266) (lf 95665565302830) (lf 1540266) (lf 1540266)) (node (lf 121510330671253) (lf 107761535647756) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153060609204125884) (lf 114362364166204) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1187857) (lf 8855391997673941401616) (lf 1187857) (lf 1187857)) (node (lf 134153036513428) (lf 963886874261880908) (lf 134153036513428) (lf 134153036513428)) (node (lf 139103053717661) (lf 936859783100186644) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260709) (lf 134155988795500) (lf 3260709) (lf 3260709))) (node (node (lf 85232590957988797898440714) (lf 1080969471201902616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 12818186276) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250187) (lf 15570141220) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 1319069) (lf 981870488727535644) (lf 1319069) (lf 1319069)) (node (lf 99739700883462732043010058) (lf 990902975072010314) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13724936103172250681428) (lf 111057922768944) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 131952334995480))) (node (node (node (lf 335889) (lf 702640711807500304) (lf 335889) (lf 335889)) (node (lf 131403384971431) (lf 8855301946572114755638) (lf 131403384971431) (lf 131403384971431)) (node (lf 135254360244374) (lf 1098955282677858316) (lf 135254360244374) (lf 135254360244374)) (node (lf 2023615) (lf 120959568216156) (lf 2023615) (lf 2023615))) (node (node (lf 3422724115) (lf 85767007469592) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 963883578008715342) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 107763279904804) (lf 942187) (lf 942187)) (lf 3309875)) (node (node (lf 33537050976269) (lf 1080980466318344216) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 127556167974950) (lf 16980123837) (lf 16980123837)) (node (lf 7449731119) (lf 114362498203686) (lf 7449731119) (lf 7449731119)) (lf 3277173)) (node (node (lf 1368103) (lf 7822257249148155150376) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 127558114336860) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986798647) (lf 114362364084274) (lf 7986798647) (lf 7986798647)) (lf 92369916461096))) (node (node (node (lf 13624500363) (lf 6862972500923845558288) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446929) (lf 954865381221695546) (lf 62126769446929) (lf 62126769446929)) (node (lf 104576584825608357357895706) (lf 107762072027156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 115461875138642) (lf 3285391) (lf 3285391))) (node (node (lf 46731190542357) (lf 1080956277062172696) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023593) (lf 666609717040283660) (lf 66524816023593) (lf 66524816023593)) (node (lf 8929278100447367282850) (lf 108863596937252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 121508719730829) (lf 8855193845887406506012) (lf 121508719730829) (lf 121508719730829)) (node (lf 35737953509409) (lf 107764958773298) (lf 35737953509409) (lf 35737953509409)) (node (lf 13577380161132323242032) (lf 107764085309488) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3383707)) (node (node (lf 8486322024707362447522) (lf 1080956277062467624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222141603906) (lf 107761535057932) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599027) (lf 945870282903142450) (lf 16980599027) (lf 16980599027)) (lf 1135002774548742190))))) (node (node (node (node (node (lf 90117) (lf 963877535123947578) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 8043735271623384268840) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410953392339) (lf 76973061996556) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315707) (lf 1044950574216921138) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887580933094851559428) (lf 7895990169053459496976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 954865383637680186) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733373595) (lf 81371108605972) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 15570862188) (lf 3244301) (lf 3244301))) (node (node (lf 10182981046451145187332) (lf 864786790262095896) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953526455) (lf 909804096918732812) (lf 12953526455) (lf 12953526455)) (node (lf 16443580645) (lf 107764488011812) (lf 16443580645) (lf 16443580645)) (lf 3244363)) (node (node (lf 8117414155484147122316) (lf 8855220867485170778140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288176160) (lf 107764958855228) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 140753663541480) (lf 107764488011824) (lf 140753663541480) (lf 140753663541480)) (lf 89619861536784))) (node (node (node (lf 1335435) (lf 963886881576763476) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 837765196256067630) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852499029) (lf 7453313345080875483148) (lf 7852499029) (lf 7852499029)) (node (lf 114852675792889672121417788) (lf 127556637884472) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5301985295) (lf 8043645186436697161744) (lf 5301985295) (lf 5301985295)) (node (lf 16443187379) (lf 8855401031261475225664) (lf 16443187379) (lf 16443187379)) (node (lf 12839492372788973043788) (lf 108864805699604) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3490077) (lf 127557443387474) (lf 3490077) (lf 3490077))) (node (node (lf 14429642887) (lf 864793387331960856) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 108861584039956) (lf 102816351084699) (lf 102816351084699)) (node (lf 131957033582820) (lf 15570878500) (lf 131957033582820) (lf 131957033582820)) (lf 3359067)) (node (node (lf 1564815) (lf 963856087936237596) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 13154902124) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443662515) (lf 13154222128) (lf 16443662515) (lf 16443662515)) (lf 107215269134360))) (node (node (node (lf 122887) (lf 79169937670160) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 8855401021365870575662) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 936859782563315724) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007727) (lf 909835988997062716) (lf 1007727) (lf 1007727))) (node (node (lf 10035244966473436872716) (lf 963849493148254224) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 65424767508531) (lf 1080981565829988428) (lf 65424767508531) (lf 65424767508531)) (node (lf 17248788689) (lf 127557308678164) (lf 17248788689) (lf 17248788689)) (lf 3162411)) (node (node (lf 12550627475) (lf 117653516156952) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 13959421988) (lf 12953559227) (lf 12953559227)) (node (lf 68727060930637) (lf 114360349753382) (lf 68727060930637) (lf 68727060930637)) (lf 3244397)) (node (node (lf 303139) (lf 783718699239850024) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 115462680338514) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980549875) (lf 127557442355248) (lf 16980549875) (lf 16980549875)) (lf 783715955829489692))) (node (node (node (lf 5033271307) (lf 6862945479326081286160) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 981884780365316150) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885273) (lf 114359141695508) (lf 8120885273) (lf 8120885273)) (node (lf 8658067521) (lf 945866985576218698) (lf 8658067521) (lf 8658067521))) (node (node (lf 10403094675) (lf 85769960259608) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 9298239993616737894484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 909820588183601188) (lf 1876163) (lf 1876163)) (lf 3211577)) (node (node (lf 85837127663781805736280084) (lf 117655797940248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 105015306240048) (lf 1564735) (lf 1564735)) (node (lf 16040943823) (lf 990885382684278826) (lf 16040943823) (lf 16040943823)) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 7600923341861002149928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967751) (lf 134148204101727) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577781943) (lf 114362498302002) (lf 16577781943) (lf 16577781943)) (lf 878307492130979886)))) (node (node (node (node (lf 155659) (lf 927848738507571264) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 963862687287787560) (lf 3825541159) (lf 3825541159)) (node (lf 120410953375891) (lf 108861046784012) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298289549712696230074) (lf 127555295084594) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887797112474236461060) (lf 9297942718657935556624) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11289920815357025861650) (lf 954868679756578880) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1126020867820175514) (lf 7453286327881157722132) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3408145) (lf 120960239321180) (lf 3408145) (lf 3408145))) (node (node (lf 10537312389) (lf 963865983540641816) (lf 10537312389) (lf 10537312389)) (node (lf 105565532897448) (lf 127552744841228) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892455) (lf 101162317971492) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 221199) (lf 819740902141902876) (lf 221199) (lf 221199)) (node (lf 9445602264933595545760) (lf 13289160895) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140753663492304) (lf 107764756480048) (lf 140753663492304) (lf 140753663492304)) (lf 878297594512916496))) (node (node (node (lf 1089541) (lf 1080981571400237142) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 8855301942174068244526) (lf 15772016811) (lf 15772016811)) (node (lf 121510330785989) (lf 846753703007846412) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224719037) (lf 127557308973112) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13892722831) (lf 927820693310636048) (lf 13892722831) (lf 13892722831)) (node (lf 12685090965) (lf 9298140903429819285568) (lf 12685090965) (lf 12685090965)) (node (lf 16980353243) (lf 990899680093896724) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 134154378182764) (lf 3440927) (lf 3440927))) (node (node (lf 204821) (lf 102262634922008) (lf 204821) (lf 204821)) (node (lf 9224227824150620029098) (lf 990873288258060308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131957033566376) (lf 13959528484) (lf 131957033566376) (lf 131957033566376)) (lf 3539291)) (node (node (lf 2214830097) (lf 8855392004271011168284) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 120959567388764) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846315699) (lf 120959567364144) (lf 16846315699) (lf 16846315699)) (lf 13086851096))) (node (node (node (lf 13355835527) (lf 981863889643962384) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 9298239972726016966702) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 1098992667683880972) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 1044946176841433148) (lf 2105591) (lf 2105591))) (node (node (lf 114358941237388) (lf 9298239956233342550032) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104730989123407855654) (lf 131949449314380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17181671584) (lf 1044956069761875988) (lf 17181671584) (lf 17181671584)) (lf 3359023)) (node (node (lf 14698373275) (lf 138546787221528) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 15570034724) (lf 12685107357) (lf 12685107357)) (node (lf 13429788191944845590604) (lf 91266713255974) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375473)) (node (node (lf 1368227) (lf 783718702192640040) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 134154378182751) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980549845) (lf 1098999263142838320) (lf 16980549845) (lf 16980549845)) (lf 107212853674012))) (node (node (node (lf 10403029131) (lf 7822176171160722800656) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688745) (lf 954863184614424630) (lf 62125695688745) (lf 62125695688745)) (node (lf 991257) (lf 747678905225494548) (lf 991257) (lf 991257)) (node (lf 17249050865) (lf 1098989372907094090) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161207443) (lf 837761893560287256) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 9298140915524447191126) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 111055640854564) (lf 1892547) (lf 1892547)) (lf 3506491)) (node (node (lf 121506572230797) (lf 138546787581976) (lf 121506572230797) (lf 121506572230797)) (node (lf 516143) (lf 13154115632) (lf 516143) (lf 516143)) (node (lf 16040714415) (lf 107763548913706) (lf 16040714415) (lf 16040714415)) (lf 3375485)) (node (node (lf 127005338443943) (lf 8855301938875533361192) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071970524325265550) (lf 882786900220477452) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131065) (lf 1098987172675878962) (lf 8121131065) (lf 8121131065)) (lf 963865988708352046)))) (node (node (node (node (lf 1204357) (lf 1080969474624847936) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 9298239969427482083368) (lf 3825606697) (lf 3825606697)) (node (lf 8929206034056095482002) (lf 990868890009862156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889558125) (lf 108864805994552) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537279629) (lf 7084387473004291375120) (lf 10537279629) (lf 10537279629)) (node (lf 12550824083) (lf 105561169952832) (lf 12550824083) (lf 12550824083)) (node (lf 51133398294557) (lf 891813891221684244) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178773) (lf 120959567495260) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 1135002771930857496) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 81370236092436) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257831) (lf 111063828348964) (lf 15638257831) (lf 15638257831)) (lf 3457359)) (node (node (lf 1319063) (lf 864776895462899740) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 13960249439) (lf 614467) (lf 614467)) (node (lf 7852679251) (lf 103361341259824) (lf 7852679251) (lf 7852679251)) (lf 89619862323216))) (node (node (node (lf 1409392645) (lf 131954482544752) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 963865983540887598) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117112149942421) (lf 945863683283238924) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345000124) (lf 127555697737784) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13892706439) (lf 79172890886160) (lf 13892706439) (lf 13892706439)) (node (lf 103366442500244) (lf 954876376337989708) (lf 103366442500244) (lf 103366442500244)) (node (lf 16980353237) (lf 127556637589524) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 127558113656924) (lf 3178789) (lf 3178789))) (node (node (lf 3959660571) (lf 954868679756480536) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 81371108990996) (lf 1548349) (lf 1548349)) (node (lf 7181262891) (lf 127558113525796) (lf 7181262891) (lf 7181262891)) (lf 3293533)) (node (node (lf 4362346513) (lf 8855401011470265925660) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 134153707094111) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727597867123) (lf 114362765885488) (lf 68727597867123) (lf 68727597867123)) (lf 117658683621400))) (node (node (node (lf 891803995751956615) (lf 6198808649475800924176) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 91277957943850287122169870) (lf 837769594302578742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135254360342726) (lf 9003001976861882023948) (lf 135254360342726) (lf 135254360342726)) (node (lf 2056431) (lf 111063963566154) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 819740897712504856) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 954876378753957966) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 1098959680724369428) (lf 876645) (lf 876645)) (lf 3162419)) (node (node (lf 51129237069845) (lf 113257751363608) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559197) (lf 107764958674982) (lf 12953559197) (lf 12953559197)) (node (lf 7584211047) (lf 127556503519270) (lf 7584211047) (lf 7584211047)) (lf 3506545)) (node (node (lf 1315106069458231330) (lf 819747499211669544) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1495254456089550860) (lf 115455969452114) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 8121147507) (lf 882808893003497522) (lf 8121147507) (lf 8121147507)) (lf 878307491728326696))) (node (node (node (lf 13624270987) (lf 756683910288834576) (lf 13624270987) (lf 13624270987)) (node (lf 35737416572945) (lf 7822284280641524072506) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357961290) (lf 6789167512429386874900) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248952513) (lf 13960249452) (lf 17248952513) (lf 17248952513))) (node (node (lf 7748434236364146507923) (lf 954855485616750616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 1135039055815180400) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 15569649700) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 103914386137229) (lf 756690504405811228) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 15570821168) (lf 1564847) (lf 1564847)) (node (lf 1657395039200723052) (lf 1044950573680050218) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3506557)) (node (node (lf 100617059360903) (lf 954855485617045544) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955422773392) (lf 9002677717688710758412) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389615675) (lf 1044946176170344498) (lf 8389615675) (lf 8389615675)) (lf 1080971124630487086)))) (node (node (node (node (lf 1204359) (lf 1135014321366990912) (lf 1204359) (lf 1204359)) (node (lf 15570641062) (lf 819750797746552878) (lf 15570641062) (lf 15570641062)) (node (lf 5704933397) (lf 1044932979480477708) (lf 5704933397) (lf 5704933397)) (node (lf 68727329235005) (lf 127556503666744) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3154255887) (lf 864770298393133072) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 8855392024062220468288) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718556749) (lf 1044936278552281108) (lf 68725718556749) (lf 68725718556749)) (node (lf 3277083) (lf 1044950575827533898) (lf 3277083) (lf 3277083))) (node (node (lf 5838921751) (lf 954863182198259736) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 801722103908155412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 13154222116) (lf 16577781927) (lf 16577781927)) (lf 3227987)) (node (node (lf 1269903) (lf 864776898415689756) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 120959433171036) (lf 1663171) (lf 1663171)) (node (lf 7718199347) (lf 13960249392) (lf 7718199347) (lf 7718199347)) (lf 107214061027352))) (node (node (node (lf 13221601413) (lf 783705503086870544) (lf 13221601413) (lf 13221601413)) (node (lf 1392780) (lf 927837188803641390) (lf 1392780) (lf 1392780)) (node (lf 134705007206549) (lf 1098986070614114316) (lf 134705007206549) (lf 134705007206549)) (node (lf 1056887) (lf 990899682778251324) (lf 1056887) (lf 1056887))) (node (node (lf 1140973581) (lf 954842293893496848) (lf 1140973581) (lf 1140973581)) (node (lf 134153036562580) (lf 1080980466318344268) (lf 134153036562580) (lf 134153036562580)) (node (lf 1135028616763703452) (lf 8117477200926966628372) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3309861)) (node (node (lf 10537361555) (lf 105561169854488) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 13154902052) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 134155988795428) (lf 16846250155) (lf 16846250155)) (lf 3162467)) (node (node (lf 12953329809) (lf 1080949680529866780) (lf 12953329809) (lf 12953329809)) (node (lf 99740291179273090748661770) (lf 127556905418815) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13724918087124272316500) (lf 1098989367538040880) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 131954482479128))) (node (node (node (lf 335897) (lf 8855139796094808195088) (lf 335897) (lf 335897)) (node (lf 131403384938639) (lf 864791192066850870) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108003719927611542) (lf 747678904554389524) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1958079) (lf 15570878660) (lf 1958079) (lf 1958079))) (node (node (lf 5570207763) (lf 954848888546885656) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 1080977168320561230) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 114360349671460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326259)) (node (node (lf 51129237020685) (lf 116556286296088) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 1098983323579875366) (lf 139101174472861) (lf 139101174472861)) (node (lf 16175194347) (lf 1044950573411614758) (lf 16175194347) (lf 16175194347)) (lf 3309941)) (node (node (lf 30239724216359) (lf 8855274917277769089064) (lf 30239724216359) (lf 30239724216359)) (node (lf 1504262754990153742) (lf 127558113550428) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 7986667575) (lf 945863685833375794) (lf 7986667575) (lf 7986667575)) (lf 819750800632234030))) (node (node (node (lf 1155085) (lf 7084333429808762830864) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678120) (lf 963872580610654266) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510733439179) (lf 909808493555744788) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 1098993770953605202) (lf 3293443) (lf 3293443))) (node (node (lf 10182728842672787832836) (lf 92367030124568) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 76972189581324) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876069) (lf 909824986230177828) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 6936696433977169445004) (lf 756690507358601244) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 70922862534705) (lf 107764085678130) (lf 70922862534705) (lf 70922862534705)) (node (lf 1657395039200722992) (lf 114361155076144) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3408255)) (node (node (lf 8486285992611741450374) (lf 92367030419496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102157552558725185994768402) (lf 909804095509135372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599019) (lf 990906279176929330) (lf 16980599019) (lf 16980599019)) (lf 878307492667850806))))) (node (node (node (node (node (lf 155653) (lf 107214866939962) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 8855392010868080934952) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092925651) (lf 1098955282677268492) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846250203) (lf 9002956961756329164850) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887797105876965343236) (lf 8043564121643404345360) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 63225878470707) (lf 9298113878533520130106) (lf 63225878470707) (lf 63225878470707)) (node (lf 1126020867820241098) (lf 1098959680723877908) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293453) (lf 134155989450868) (lf 3293453) (lf 3293453))) (node (node (lf 10537312403) (lf 95662612267032) (lf 10537312403) (lf 10537312403)) (node (lf 12416639145) (lf 114358605307916) (lf 12416639145) (lf 12416639145)) (node (lf 15638241477) (lf 114361557778468) (lf 15638241477) (lf 15638241477)) (lf 3260747)) (node (node (lf 8117414157133615890572) (lf 783712105122873372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268019740704) (lf 107764756766780) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132507124957392) (lf 114361557778480) (lf 132507124957392) (lf 132507124957392)) (lf 107212047581200))) (node (node (node (lf 1597579) (lf 116561319755860) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 864786791067549742) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241820693) (lf 936849886958518284) (lf 6241820693) (lf 6241820693)) (node (lf 139105067245789) (lf 1098987173078532152) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956875) (lf 8855301925681393827856) (lf 9731956875) (lf 9731956875)) (node (lf 12685041813) (lf 963875881427320896) (lf 12685041813) (lf 12685041813)) (node (lf 12839352759550854397980) (lf 909834886801080340) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3522845) (lf 127558114476124) (lf 3522845) (lf 3522845))) (node (node (lf 14429905047) (lf 102259682131992) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 909832138022010900) (lf 138001260109995) (lf 138001260109995)) (node (lf 1080992019110461608) (lf 127556905418788) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391835)) (node (node (lf 855771900466610318) (lf 1080949679992700956) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026937276495052932) (lf 13154222175) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577880275) (lf 134153572876336) (lf 16577880275) (lf 16577880275)) (lf 5100560408))) (node (node (node (lf 188423) (lf 927820693310210064) (lf 188423) (lf 188423)) (node (lf 26941189349415) (lf 963865985822670894) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098995421161226388) (lf 1044946173620207628) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974959) (lf 990900782289879100) (lf 974959) (lf 974959))) (node (node (lf 114908697059469) (lf 9298122862643030704144) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 117655797940300) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832771233) (lf 114359142285332) (lf 14832771233) (lf 14832771233)) (lf 3244331)) (node (node (lf 14698111123) (lf 119852807847960) (lf 14698111123) (lf 14698111123)) (node (lf 1548475) (lf 115455096930340) (lf 1548475) (lf 1548475)) (node (lf 13429788193594314408036) (lf 945847186716229670) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260781)) (node (node (lf 319523) (lf 7822203205952626606120) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 120960238477404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662549) (lf 115455969345584) (lf 16443662549) (lf 16443662549)) (lf 878307490923020316))) (node (node (node (lf 2885902347) (lf 7084306408210998558736) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 1080963973643862070) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 991317) (lf 127553281228820) (lf 991317) (lf 991317)) (node (lf 8658034801) (lf 990902981850005578) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013707411) (lf 1134992876326060056) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1135023662652391508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 101158828245028) (lf 1876131) (lf 1876131)) (lf 3277113)) (node (node (lf 85837127663781805736280076) (lf 119854821228568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 105015708942384) (lf 532543) (lf 532543)) (node (lf 16040943791) (lf 93465736511530) (lf 16040943791) (lf 16040943791)) (lf 3539321)) (node (node (lf 88859811120685952419553314) (lf 7822284270745919422504) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1071971074416656582) (lf 666609713080860684) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577650871) (lf 945864785345003570) (lf 16577650871) (lf 16577650871)) (lf 95668450983982)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870336271843392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 981877085797302312) (lf 31339370061861) (lf 31339370061861)) (node (lf 8043744303020015894674) (lf 909804095509233676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072701) (lf 1099005864373551154) (lf 2072701) (lf 2072701))) (node (node (lf 9731940491) (lf 7084369458605781860368) (lf 9731940491) (lf 9731940491)) (node (lf 12550856883) (lf 963875879145537600) (lf 12550856883) (lf 12550856883)) (node (lf 1126020317460381850) (lf 936846588960456724) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457297) (lf 134154378854516) (lf 3457297) (lf 3457297))) (node (node (lf 14295474325) (lf 981880382318559256) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 76973062479884) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 107764756480036) (lf 16040927463) (lf 16040927463)) (lf 3490125)) (node (node (lf 188431) (lf 837755297698627612) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 13289160799) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990771) (lf 114361826246704) (lf 1990771) (lf 1990771)) (lf 878301992559493136))) (node (node (node (lf 106501) (lf 117660831383638) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 864786794020339758) (lf 12550758539) (lf 12550758539)) (node (lf 134705007206611) (lf 108864805634060) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664395965) (lf 945857084065988664) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11745222795) (lf 963849490866470928) (lf 11745222795) (lf 11745222795)) (node (lf 16443220153) (lf 1080969471739166784) (lf 16443220153) (lf 16443220153)) (node (lf 14832853149) (lf 127556503371796) (lf 14832853149) (lf 14832853149)) (node (lf 3473695) (lf 1044956073922625618) (lf 3473695) (lf 3473695))) (node (node (lf 3825410069) (lf 1135009369000722456) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 127556167827476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925227) (lf 134154378182692) (lf 1925227) (lf 1925227)) (lf 3178845)) (node (node (lf 4362346525) (lf 954848890963263516) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 15570878655) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16309182643) (lf 15570878512) (lf 16309182643) (lf 16309182643)) (lf 113262784528408))) (node (node (node (lf 11208417415) (lf 1080943082922508304) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060967) (lf 1135002771931463726) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116164807) (lf 1044950571666784268) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 127557309005884) (lf 2105583) (lf 2105583))) (node (node (lf 936836693155233932) (lf 1134986279257047056) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 1135039055815114828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140752254009504) (lf 990873289130475540) (lf 140752254009504) (lf 140752254009504)) (lf 3408175)) (node (node (lf 8043618171440365453450) (lf 954876376337989656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 134148203995172) (lf 16980091067) (lf 16980091067)) (node (lf 13429788193594314358860) (lf 1098969576328527910) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3408241)) (node (node (lf 1400995) (lf 9297942731852075089960) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 990907373118521426) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547861) (lf 15570141232) (lf 16443547861) (lf 16443547861)) (lf 783718705078321192))) (node (node (node (lf 11476770955) (lf 7895963147455695224848) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622097) (lf 1080963974181027894) (lf 35737416622097) (lf 35737416622097)) (node (lf 1794139) (lf 882796796362145812) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 115462681165906) (lf 2105597) (lf 2105597))) (node (node (lf 12013756563) (lf 864783491727163416) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 1135024762164019286) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 13959036964) (lf 1892515) (lf 1892515)) (lf 3178813)) (node (node (lf 88521223348365) (lf 6420223628153316507676) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 111057050353712) (lf 1581247) (lf 1581247)) (node (lf 8855513644349823500462) (lf 1098986072627380266) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 100616656707719) (lf 864783495485456424) (lf 100616656707719) (lf 100616656707719)) (node (lf 16174948559) (lf 8117234002149041668108) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259515448) (lf 936859785113452594) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 963877534318641198)))) (node (node (node (node (lf 1335429) (lf 1080971125838446656) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 1134999473396580392) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 127552744456204) (lf 1744981) (lf 1744981)) (node (lf 70926889492541) (lf 909834889216999480) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537246853) (lf 837748700628860944) (lf 10537246853) (lf 10537246853)) (node (lf 16308986035) (lf 1135012667535753280) (lf 16308986035) (lf 16308986035)) (node (lf 68725718605901) (lf 7453313349478921994260) (lf 68725718605901) (lf 68725718605901)) (node (lf 3277077) (lf 15570878572) (lf 3277077) (lf 3277077))) (node (node (lf 3691192343) (lf 837769590141796376) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 860278798225293332) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911047) (lf 13960249380) (lf 16040911047) (lf 16040911047)) (lf 3490127)) (node (node (lf 1319055) (lf 7822284264148849655836) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 115461875818578) (lf 680003) (lf 680003)) (node (lf 7852679219) (lf 1098981670956531760) (lf 7852679219) (lf 7852679219)) (lf 107212048367632))) (node (node (node (lf 2483134469) (lf 138551552344184) (lf 2483134469) (lf 2483134469)) (node (lf 12684976269) (lf 981880382318805038) (lf 12684976269) (lf 12684976269)) (node (lf 134704470319253) (lf 990899679557025804) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153060609606779068) (lf 108864806027324) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13892968591) (lf 1134986279256686608) (lf 13892968591) (lf 13892968591)) (node (lf 134153036562610) (lf 1080977167783411788) (lf 134153036562610) (lf 134153036562610)) (node (lf 14832803997) (lf 108861584146452) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 1099005867192123484) (lf 3195173) (lf 3195173))) (node (node (lf 6107144219) (lf 963875879145439256) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 105014500835364) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943819) (lf 120953527566372) (lf 16040943819) (lf 16040943819)) (lf 3342685)) (node (node (lf 10805813393) (lf 963856090218020892) (lf 10805813393) (lf 10805813393)) (node (lf 50033081294923) (lf 114362766057546) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867093) (lf 990902974870536240) (lf 68727597867093) (lf 68727597867093)) (lf 117660831105048))) (node (node (node (lf 2751668241) (lf 6420169578360718196752) (lf 2751668241) (lf 2751668241)) (node (lf 91277957943850287122137102) (lf 864791189114060854) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211594469526) (lf 127552744947724) (lf 118211594469526) (lf 118211594469526)) (node (lf 2056383) (lf 13960265924) (lf 2056383) (lf 2056383))) (node (node (lf 1543675923) (lf 837755296490422296) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 9298113889528636407886) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 91262686642212) (lf 942181) (lf 942181)) (lf 3195187)) (node (node (lf 33537319477269) (lf 963886874261880856) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980123837) (lf 107763280371750) (lf 16980123837) (lf 16980123837)) (node (lf 7584211023) (lf 107763280478246) (lf 7584211023) (lf 7584211023)) (lf 3539313)) (node (node (lf 10773348921001831055364) (lf 7084387486198430908456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 1098993770618060882) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 108864805945394) (lf 8121147479) (lf 8121147479)) (lf 1080956280485314600))) (node (node (node (lf 11476885643) (lf 9297915697060171284496) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 8855301948771138011194) (lf 62126769446953) (lf 62126769446953)) (node (lf 104575551798932480008470554) (lf 882798995385434132) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105537) (lf 134154378838132) (lf 2105537) (lf 2105537))) (node (node (lf 1220629) (lf 963862685005709336) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 13154902111) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 7248150564) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 121506572181645) (lf 7600815248872875294748) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 134153237332016) (lf 1581121) (lf 1581121)) (node (lf 13577380161132323242032) (lf 1044956071238271018) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3539325)) (node (node (lf 127005875364007) (lf 963862685006004264) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 76969035464716) (lf 1728595) (lf 1728595)) (node (lf 8255332411) (lf 909824988512075826) (lf 8255332411) (lf 8255332411)) (lf 95668451344430)))) (node (node (node (node (lf 1335431) (lf 117660831105100) (lf 1335431) (lf 1335431)) (node (lf 15570763945) (lf 7084387489496965791790) (lf 15570763945) (lf 15570763945)) (node (lf 64327672045651) (lf 801717706734059532) (lf 64327672045651) (lf 64327672045651)) (node (lf 68726792364093) (lf 107764488437816) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5301739535) (lf 7600923328666862616592) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 954868682172563520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995575837) (lf 828743702544842772) (lf 51132995575837) (lf 51132995575837)) (node (lf 3375389) (lf 1044956073385754698) (lf 3375389) (lf 3375389))) (node (node (lf 12282159251) (lf 1080963973643681816) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 846758100181942292) (lf 103916399648939) (lf 103916399648939)) (node (lf 15503777959) (lf 134153572876324) (lf 15503777959) (lf 15503777959)) (lf 3277139)) (node (node (lf 1564827) (lf 9298023790048298139676) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 15570862143) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 115461874925616) (lf 16577896691) (lf 16577896691)) (lf 107214597963800))) (node (node (node (lf 13221666949) (lf 819734300642705424) (lf 13221666949) (lf 13221666949)) (node (lf 12617859212) (lf 8855392014166615818286) (lf 12617859212) (lf 12617859212)) (node (lf 134704470204565) (lf 909835985775837196) (lf 134704470204565) (lf 134704470204565)) (node (lf 1056879) (lf 127556503699516) (lf 1056879) (lf 1056879))) (node (node (lf 3288473615) (lf 9298113855443775946768) (lf 3288473615) (lf 3288473615)) (node (lf 1499191) (lf 116556286296140) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 1044946174157078548) (lf 778331) (lf 778331)) (lf 3326245)) (node (node (lf 10537361547) (lf 1135012667535654936) (lf 10537361547) (lf 10537361547)) (node (lf 1423172670715281436) (lf 13154115620) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15772246187) (lf 134148204101668) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 1319057) (lf 1134992876326813724) (lf 1319057) (lf 1319057)) (node (lf 99740291233316286277107722) (lf 127556905590858) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13724936101522781798484) (lf 15570960432) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 10939727896))) (node (node (node (lf 9740061028098951397380) (lf 702640714760290320) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 855780147877691534) (lf 9298023804341949300790) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 712789) (lf 81367081975828) (lf 712789) (lf 712789)) (node (lf 1153058960071049406) (lf 13289160812) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 3422773267) (lf 963856087935844376) (lf 3422773267) (lf 3422773267)) (node (lf 135801968418983) (lf 1135020364117508174) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 990883183660941348) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 51131384569877) (lf 1135023662652096536) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548445) (lf 107764958707754) (lf 1548445) (lf 1548445)) (node (lf 16175194343) (lf 1044956070969835558) (lf 16175194343) (lf 16175194343)) (lf 3342709)) (node (node (lf 30239724199943) (lf 837761897721184296) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 120953527591004) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880279) (lf 127556503617586) (lf 16577880279) (lf 16577880279)) (lf 837765199141748782))) (node (node (node (lf 15944059559947) (lf 783705505100316688) (lf 15944059559947) (lf 15944059559947)) (node (lf 11216124826914795094032) (lf 1080966172667117626) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003542139091) (lf 114359141793812) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326211) (lf 127558114377820) (lf 3326211) (lf 3326211))) (node (node (lf 10182981046451145187346) (lf 1134999473395925016) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279021593) (lf 107764958461964) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852630117) (lf 114361155076132) (lf 7852630117) (lf 7852630117)) (lf 3522881)) (node (node (lf 8117288054694580748428) (lf 9297915703657241051164) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96716463925156082222497824) (lf 107764958822456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1657395039200706608) (lf 990889780730806320) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3473791)) (node (node (lf 8486322021408760414342) (lf 1134999473396219944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438002440724053245970) (lf 114358604824588) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599003) (lf 127557308923954) (lf 16980599003) (lf 16980599003)) (lf 107214598504502))))) (node (node (node (node (node (lf 155655) (lf 1135014320964337722) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 954855488033030184) (lf 2751782949) (lf 2751782949)) (node (lf 118211795902611) (lf 828739301008605196) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846250171) (lf 1044956071775141938) (lf 16846250171) (lf 16846250171))) (node (node (lf 9887797112474236461066) (lf 8855220860888101011472) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11289668611578869858322) (lf 1135009369001230394) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 990912328639266970) (lf 882803393432010772) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 134153572876396) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670547) (lf 927837185984806936) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719529) (lf 945832893937762316) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443547845) (lf 990893079265738788) (lf 16443547845) (lf 16443547845)) (lf 3342667)) (node (node (lf 270363) (lf 7084369465202851627036) (lf 270363) (lf 270363)) (node (lf 869299194305118368) (lf 909830485197799484) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140753663541456) (lf 127555697311792) (lf 140753663541456) (lf 140753663541456)) (lf 878287698908119056))) (node (node (node (lf 1597587) (lf 1135023667417153620) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 7822284274044454305838) (lf 12550791339) (lf 12550791339)) (node (lf 7852433429) (lf 8117396131735627300876) (lf 7852433429) (lf 7852433429)) (node (lf 139105067245757) (lf 1044946176572997688) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9731956871) (lf 864770301345923088) (lf 9731956871) (lf 9731956871)) (node (lf 16443220147) (lf 8855419045659984740416) (lf 16443220147) (lf 16443220147)) (node (lf 12839492372788973043740) (lf 114362363838484) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3359007) (lf 120960238583900) (lf 3359007) (lf 3359007))) (node (node (lf 1677910037) (lf 954865381221548056) (lf 1677910037) (lf 1677910037)) (node (lf 138001260044443) (lf 909808494965243924) (lf 138001260044443) (lf 138001260044443)) (node (lf 128108541542568) (lf 120960238452772) (lf 128108541542568) (lf 128108541542568)) (lf 3473755)) (node (node (lf 1318945) (lf 85769960652828) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 134153573490804) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880243) (lf 13960265776) (lf 16577880243) (lf 16577880243)) (lf 10939367448))) (node (node (node (lf 319495) (lf 954842291477086224) (lf 319495) (lf 319495)) (node (lf 26941189349391) (lf 981880384332185646) (lf 26941189349391) (lf 26941189349391)) (node (lf 9003002017000365523092) (lf 9002920912068589207564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 115457138689183988937637950) (lf 127556637917244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 114909770817677) (lf 981863891657768976) (lf 114909770817677) (lf 114909770817677)) (node (lf 65424633258023) (lf 1135024762163740748) (lf 65424633258023) (lf 65424633258023)) (node (lf 17181671632) (lf 1098992668220751892) (lf 17181671632) (lf 17181671632)) (lf 3309867)) (node (node (lf 12550627467) (lf 131948912148504) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 120952655151140) (lf 12685107357) (lf 12685107357)) (node (lf 13429734148749317144652) (lf 990883183661023270) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309933)) (node (node (lf 352291) (lf 7895990182247599030312) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 15570960479) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104664461525) (lf 127558113525808) (lf 139104664461525) (lf 139104664461525)) (lf 954870333855924252))) (node (node (node (lf 5033517067) (lf 756683907336044560) (lf 5033517067) (lf 5033517067)) (node (lf 35737416622121) (lf 100063611813942) (lf 35737416622121) (lf 35737416622121)) (node (lf 696345) (lf 81371108507668) (lf 696345) (lf 696345)) (node (lf 8658034753) (lf 127556906418250) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161191059) (lf 783718697226534936) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8855419057754612645974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 13153730596) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 86322065875085) (lf 131949449314328) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 105015977410608) (lf 516155) (lf 516155)) (node (lf 16040911055) (lf 1098971775351783466) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 100617059377319) (lf 7896071247040891846696) (lf 100617059377319) (lf 100617059377319)) (node (lf 936862535504150670) (lf 666609713886167052) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1112522164304265398) (lf 990900781618790450) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 927837191689322542)))) (node (node (node (node (lf 1106053) (lf 963877535526600768) (lf 1106053) (lf 1106053)) (node (lf 3288670245) (lf 9298140890235679752232) (lf 3288670245) (lf 3288670245)) (node (lf 8929188018558074372242) (lf 114358604922892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727732084845) (lf 1098976173398786098) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537246859) (lf 8855256889685120040976) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 981890277923455040) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 1044932980017348628) (lf 1810525) (lf 1810525)) (node (lf 3490065) (lf 127557443305554) (lf 3490065) (lf 3490065))) (node (node (lf 14295408773) (lf 1080959575597105176) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 1098955282677751820) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577798375) (lf 127555965780004) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 86441664369572614215221262) (lf 7822257242551085383708) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 111063829307466) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986913395) (lf 990895278289027120) (lf 7986913395) (lf 7986913395)) (lf 878307490117713936))) (node (node (node (lf 172037) (lf 1135024766928781398) (lf 172037) (lf 172037)) (node (lf 15772115115) (lf 9298023799943902789678) (lf 15772115115) (lf 15772115115)) (node (lf 121510330785941) (lf 909834886264209420) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153060609606975708) (lf 1044956072177795128) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892706443) (lf 981863889644388368) (lf 13892706443) (lf 13892706443)) (node (lf 16443187349) (lf 9298239982621621616704) (lf 16443187349) (lf 16443187349)) (node (lf 139103053766869) (lf 107762072518676) (lf 139103053766869) (lf 139103053766869)) (node (lf 3490079) (lf 127557442568274) (lf 3490079) (lf 3490079))) (node (node (lf 466969) (lf 105558217064472) (lf 466969) (lf 466969)) (node (lf 9224227824150619963546) (lf 127553281712148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742795) (lf 127557442355236) (lf 7315742795) (lf 7315742795)) (lf 3244381)) (node (node (lf 2214797329) (lf 9298113862040845713436) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177349128326) (lf 15570878559) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224480056519836713138) (lf 13288439856) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 116553870237720))) (node (node (node (lf 13355901063) (lf 79172890460176) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 7084387493895012302902) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 1044956069225005068) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105535) (lf 1044956072446230588) (lf 2105535) (lf 2105535))) (node (node (lf 114359947894926) (lf 756690501989793816) (lf 114359947894926) (lf 114359947894926)) (node (lf 93696104730989123407757334) (lf 138546787582028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17181573280) (lf 127553281818644) (lf 17181573280) (lf 17181573280)) (lf 3506479)) (node (node (lf 1286173) (lf 963883575726948376) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 105014500917286) (lf 139100906021021) (lf 139100906021021)) (node (lf 1957999) (lf 1044936279760240678) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 1466531) (lf 7084369471799921393704) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 127557443248210) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135041812513980628) (lf 134155988795440) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 878297596123529256))) (node (node (node (lf 13624254603) (lf 8043537100045640073232) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446959) (lf 1135007169977974838) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133398278219) (lf 747678909252026388) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050817) (lf 120960239304796) (lf 17249050817) (lf 17249050817))) (node (node (lf 14161240211) (lf 92364077334552) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 1080983765390327898) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 115454224236580) (lf 1990891) (lf 1990891)) (lf 3277117)) (node (node (lf 121506840682645) (lf 6862945485923151052828) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 13959159856) (lf 1564859) (lf 1564859)) (node (lf 1974385) (lf 127556637769770) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 127005875314855) (lf 9298023796645367906344) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448465) (lf 1044916486805815308) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 7748542335944778924082) (lf 2056315) (lf 2056315)) (lf 981880387217866798)))) (node (node (node (node (lf 1597573) (lf 105564055994432) (lf 1597573) (lf 1597573)) (node (lf 12349415590) (lf 7084369475098456277038) (lf 12349415590) (lf 12349415590)) (node (lf 6241820755) (lf 76973062094860) (lf 6241820755) (lf 6241820755)) (node (lf 68727329366109) (lf 114362364133432) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 702640716170477700) (lf 8855274904083629555728) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308920467) (lf 8855365002464456196160) (lf 16308920467) (lf 16308920467)) (node (lf 51133398229021) (lf 936849887495389204) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293461) (lf 134155989467252) (lf 3293461) (lf 3293461))) (node (node (lf 5838675991) (lf 864791188308672536) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 105013292957716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040911015) (lf 120959433146404) (lf 16040911015) (lf 16040911015)) (lf 3539279)) (node (node (lf 1564833) (lf 8043645193033766928412) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 115461875032146) (lf 1614019) (lf 1614019)) (node (lf 7986896947) (lf 13289160752) (lf 7986896947) (lf 7986896947)) (lf 107212852920344))) (node (node (node (lf 2483200005) (lf 702640708586242064) (lf 2483200005) (lf 2483200005)) (node (lf 12617859212) (lf 1080959575597350958) (lf 12617859212) (lf 12617859212)) (node (lf 134705007206597) (lf 127556503306252) (lf 134705007206597) (lf 134705007206597)) (node (lf 1139548161054572732) (lf 909834889485434940) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7600842263877932630150) (lf 927820696129224720) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134152768077972) (lf 113257751363660) (lf 134152768077972) (lf 134152768077972)) (node (lf 16980353181) (lf 1098987170662613012) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 1098999263142969436) (lf 3227941) (lf 3227941))) (node (node (lf 6107389979) (lf 981890277923356696) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 93464864047140) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943787) (lf 1098999263142838308) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 12953329821) (lf 9298122869240100470812) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385855918146) (lf 945866978798223434) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13724936103172250681444) (lf 127556905418800) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 119859854393368))) (node (node (node (lf 204817) (lf 7084252365015470014480) (lf 204817) (lf 204817)) (node (lf 96218744414351) (lf 7822284278442500816950) (lf 96218744414351) (lf 96218744414351)) (node (lf 135254360342678) (lf 1099005861823414284) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023663) (lf 115462010077266) (lf 2023663) (lf 2023663))) (node (node (lf 1812111379) (lf 864776894657298456) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8043744299713359953998) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 828753594659684388) (lf 942183) (lf 942183)) (lf 3227955)) (node (node (lf 51129505521685) (lf 981901273039798296) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953559197) (lf 945860936248999974) (lf 12953559197) (lf 12953559197)) (node (lf 7584210991) (lf 1098986072358944806) (lf 7584210991) (lf 7584210991)) (lf 3178869)) (node (node (lf 1315106069256880132) (lf 837761894768394280) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1504253957890457614) (lf 127558113525823) (lf 1504253957890457614) (lf 1504253957890457614)) (node (lf 8121147447) (lf 909834888814346290) (lf 8121147447) (lf 8121147447)) (lf 1080971124227833896))) (node (node (node (lf 13624369291) (lf 6715398548333900709904) (lf 13624369291) (lf 13624369291)) (node (lf 62125695639569) (lf 864793391090106426) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357961242) (lf 828743699055116308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 127557443289170) (lf 3162371) (lf 3162371))) (node (node (lf 15944596496389) (lf 981877083783626776) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953443865) (lf 860268902083624972) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990819) (lf 134148203610148) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 121508719730837) (lf 7822176177757792567324) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222010417) (lf 134148203995184) (lf 35738222010417) (lf 35738222010417)) (node (lf 1657386792662171696) (lf 127554758213674) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3359103)) (node (node (lf 6715398561535624495238) (lf 981877083783921704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033618231379) (lf 828739301008506892) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255135803) (lf 9002920932959310135346) (lf 8255135803) (lf 8255135803)) (lf 107214061633582)))) (node (node (node (node (lf 1597575) (lf 13087211596) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 837765193303277614) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 9002812825677532119052) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658419772) (lf 114362498351160) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301723147) (lf 7822284257551779889168) (lf 5301723147) (lf 5301723147)) (node (lf 12685090995) (lf 9298113881832055013440) (lf 12685090995) (lf 12685090995)) (node (lf 68725718556701) (lf 882808890990231572) (lf 68725718556701) (lf 68725718556701)) (node (lf 3391773) (lf 127556905697354) (lf 3391773) (lf 3391773))) (node (node (lf 14429642899) (lf 100063611633688) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 107764958527508) (lf 103916399583387) (lf 103916399583387)) (node (lf 132506789404841) (lf 13960265764) (lf 132506789404841) (lf 132506789404841)) (lf 3293523)) (node (node (lf 1237135) (lf 927827290380402716) (lf 1237135) (lf 1237135)) (node (lf 125358554259650) (lf 15570862271) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846332147) (lf 120959433146416) (lf 16846332147) (lf 16846332147)) (lf 107214866432024))) (node (node (node (lf 107762072780933) (lf 837748699420622864) (lf 107762072780933) (lf 107762072780933)) (node (lf 12617859212) (lf 954858786567913518) (lf 12617859212) (lf 12617859212)) (node (lf 1098999269653364932) (lf 114362497990668) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056831) (lf 107764756873276) (lf 1056831) (lf 1056831))) (node (node (lf 3288473613) (lf 8043744265628499492880) (lf 3288473613) (lf 3288473613)) (node (lf 31339772796967) (lf 1135023662652096588) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 9002920916466635718676) (lf 778327) (lf 778327)) (lf 3162407)) (node (node (lf 12550643867) (lf 113254932774936) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656265465914) (lf 13288333348) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1126030764498567338) (lf 828753594659766310) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342691)) (node (node (lf 1581217) (lf 6862972514117985091624) (lf 1581217) (lf 1581217)) (node (lf 99740291233317385788735498) (lf 111057922941002) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250566740) (lf 13959528496) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 13087211544))) (node (node (node (lf 1138699) (lf 6420223621556246741008) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 954863182198439990) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 991319) (lf 828743699055018004) (lf 991319) (lf 991319)) (node (lf 8658067577) (lf 134153707749492) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570453523) (lf 981870486713761816) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 963886876543598676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 127554489204772) (lf 1925349) (lf 1925349)) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 981902372551442456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2072765) (lf 107763548807210) (lf 2072765) (lf 2072765)) (node (lf 16175194319) (lf 107763548422186) (lf 16175194319) (lf 16175194319)) (lf 3252619)) (node (node (lf 56628540203047) (lf 9297996775047603634216) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967755) (lf 15570141279) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880247) (lf 107764085784626) (lf 16577880247) (lf 16577880247)) (lf 864786796906020910))) (node (node (node (lf 15944059559941) (lf 7600842263873569800208) (lf 15944059559941) (lf 15944059559941)) (node (lf 11216124835161333628944) (lf 102262635069498) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 121510733439131) (lf 990873288056373268) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 120959433277532) (lf 3211529) (lf 3211529))) (node (node (lf 10182981044251920580612) (lf 819750793317302296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308765289750265880) (lf 107761535541260) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7315693605) (lf 97863783039012) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 7084333436405832597532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241712) (lf 107764488331320) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507192074449) (lf 127555294609456) (lf 132507192074449) (lf 132507192074449)) (lf 3506559)) (node (node (lf 8486322024707295297670) (lf 7822347321140702724136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 990868890009763852) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980598971) (lf 1098992670234017842) (lf 16980598971) (lf 16980598971)) (lf 878307492936286266))))))
set_option maxRecDepth 524288 in
private def p25854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9e358818e8d371aac0c7467d8d4e063a09cc69b0271003633e800c8cf719ec00646778cee00320ebc1c309fa075a7d5c03d08720e9218ac36706290c661b3831886370d9c18d4477897a11da1ebc4c107ad0f6e26083da87730e4c1dc43bd87260ef21dbc393076d0ffe1ca83fe9f2b0dbc7ca438f837e0e3a75dc3971d753e160e68f849eef0dbc7bb4f81873a3e0279ac51d1e693d862998f609e6f16b479b4f2187363c82783c4ff1e0d3c660dc8f189e3b0d9c78e4f2587363c921d1c39707453bce1cb8ef28b170dcc2c5425f86e6097a132c37304c90e861cb83a0874b0e5c1d2439f872e0e7a1e1c39b07850f061cd83c085c30dc417042e586e20b92173c37105cd0cc61b7833086570dbc195432986de0ca20fec1cb03f907e60e581f883ff072c0ff4413873a104a206c39d081907de0e581f687630e641d842df86e20b7a171c37105c53b360568ecc853b073c14e4233839a08ca1d9c39907650ebe1cc83ae87570e641d543ad87320eb21e2c39b07890f1e1cd83c688230e74208438986da0e221c3c36d070d3b261cd8ec886b706dc1ad4eff86e23bfa671c03b1db515260e585488ec700f4671426183ee07f428b82608d531aa40c746df8ec61b7a7d4c04903493e9e2b085828eb71a5c3ad425b8cba096c0d24fa5839e17fc2fc829c9f4702c405680289f4312cc2654f9f8832109c654440f873a103a636c42718d93e761b980a90b153e6e0d683350266058a7ccc1630d4b1bfc3524f97826e17dc1fb84769f2b17fc1954f938a26149a7c8c55d0ab613e23b0c7630ec123a67c88f9311da0bbc4744f9385f60bd44e74f9185fa0bcc17c89169f07144c2924e7b9962106c73d440f8b5a103a4e9c9d31f053e3e1ce83970889201640287ca9f1b04f4047817a9f1719ac318440f81e2103a7c4c9490102213a7c3c93b066a24aa402c819066a20127c2c39b0a7a13e2196c36f06591b26298806109b6088c39f86f10d91274e7c282f705da274a7c2c9ed05e2296a7c1c91f11f60bac49d4f8181ce10427bfc51b0a2e19727bec22706550a260e482889ef709c45164f79873a039c2074f778bfe0cb27baca93134e0cd453f4f73873a103a340c7370d013b760e5851303f11b2e76e86ca9ee3026c12a432f86de0cba7b7c13f0301098e1b982629edb0db40db83869ed7097c7b4c5690aca13e27b3c12f02562fa21c7c675071d30d661a8c39079230ba7b2c12b18ed31ce0958c729ec70f2c73f4f61838e019c1124f5f81b600dc2108efb1ebb3bd407f46978e6e1a5a34cc6f10d313d6e27384e90c153b4628e8ed087170db433a81bf07153d6633a81bf07193d5e2ab836b04e2026c129474d8cc217c42a184950c4615e43b6876f0e990d6e1ad8f558cde0e327a9c66307013d460dd838c8c73024c0478639009200a27a7c4fd1e9b00c47814f4b8d861aca7a4c1bd1e593cfe33a8f3e9e8f04bc0958c909e8b04ac21380fe8da7019c11140d18ece1b4a065c0d1032a032a7a1c12b18f13d06135827510f53cfe0df84ce9e7b3cf428084ff1d0d3cf668d84fd1a393366107820919b13cee67382071a813ce673984fd1ce93cde0788412859b0da41664f3585a23b42799ced5005204ec0d24f318ef21b2a635cc5d040e31aa34fc76f0d3d3cbe2fd85f909f13cb605480ce9a8733b41038d4283f7072c0fd4f2580de0f12768c1cb1da139867398f251cc13cae1b6838e9e53140c2924f27826a11e2792c3cd18613c8e2ab826b0af50fa605a83e89e4301bc1e34f1f9ce60f3c618418d86d2076c2ab8255031a0b3a78ec5f7026e0c6278dc36f0c0e156c32e4f19896a132a1d1c03d074506160df838e8307060c0c881849e2f1ad433fc7690cfd3c562b085869e2711b430684ba9e2319ac3174f0f8e861ada786c617079e152a785c4e309ba0eba784c617085216f2783c1c3006a075a782c52f0a8d3c0e0e181d68e871d7c3a14f018c3216f277fc5e5024a0b8a77ec42101b6040277dc50103ad3be62f2812508ad3bde0808ef58d721a563a486949de700ec1d14ef182b60f3c0454eef8abe161a775c1950326098c32b82e48b171584131454d87363baa2a4c513042a0b5c02681fc89a7153426985488b0b1614326858a9ddb14bc1e4854a9dd714f403c83c49dd304bc2f5884e9dcf13e42b6859f0cb93b9607180e103493b8e36987670ead0fa62b583e89dc30e5c1ee83a309be0f1275fc37304c118e60b3816d011e06940708ebe8c6f18dc32486389d7f072c04b802902ce05b475f4edf8c8e15ec3bb8edd8ef21d2a380c7670e01338e1cb8edc8e3b14c42978ce28d871d9c36146d58a623b7a33cc6790e391b0636087690da93b7e3a0854a9dbb141c21e83a49db70e5c28283a284bb0dcc12e46d7806200b401586d717f23b661cb83a29daf318468182ab1a191b5e5fc850518011afe3b386be8d8b1b5c3af86c48d1b1d443464ed5823e048c0144ed382420474014438d86da0e32768c05103f93b3e37387790ed50e0e1b283829d9b193c326822904c13b2e0c9819903013b2609e8141078d385670a83cd1c393b1e0e5801f09d607fa0eac1c303a93b0e3278649027e0cb23c8c791102a1e3c13887e28f233b0c3f9826d0f213b16137827910f13b0e13782790f153b060248ebf809a069275ec26f04f2222275dc03b0749) (q (ReplayFast.packedGroup 6 0x182424450b3814a029c0144f7d9efa0e12858c1330be60c62826c1bf209942be2f182e6a15b0fcc267508786ae0e320ddc1bb015242b48438ebea15b422c11a8f58a15712847e250a98dd21cf2853c6bd0d5d42962a188eea14725ac7e2892aa14337341078d38870f06ec1c3509f842233ca7e2c3391f894276684820f1b0d426e7698029051e0b8a843c64d210d4266149832ca12f3b5422c509589be148a849c2f5022a175c167438786a20e1a848ce330bd63ae2847c3670be61554358508d824a116a845c3510481399661a876d1cc903ae07780eb0349422620184529ffb27f44eb8ffd12e5421e1a8838ca10b045408b8a60a1070d543555081827e0d1c0bd507f837212d4264507d8cc617c424a8ff4a0f719242c3507986360e0c83bc6e90de941d6373831a8d2312dc0dc8f6e8a5706ac33080810d2114a629484dd0a5541ce05881f304c51a3634680c2a0e3100c22b506f82660d9c0d5906f017e057a837c69d017a19f282cc56b20b141b60cf82e6a0d719d426550698be2188a833d05502c5419632885df0bca3de42445063824a1162830c09d013628ea82fcfa304c541761ce839b090d416e2a78feea0b302d41315057827e05fa38bc6a70e2d413633a84cc9e570c1c795864b0c9a4132352c6a502c9415635186ea9f8b04cc2f98fc502c9414e3528620a0a308a475f504f8de21baa824c1e704be097432b9048a09b079c825c2632093067c1724fff86863ffa823c2271e4f02d479350458caa18d280dc36f2035410e0cd80cea08314641d8503f8d3e059281ec141095a060281dc14b065940e60de866d099d058607c8160a06f0e0c81ac16520671a8c37d46918a861a427dfc66d1f7d40c633884cea05f19ac78a4fffa002089c1c68191032a3ffa816c6531f9540ae3398f509ed719b47b54ffb843e3d560998f54827b04ec09e80289eab0ce47fd46ab83763d52346c68d0d5540a63928710a04f04ec083817ea04b192c3288634847f08cc11f50238cda17fc31a50218bba197280fc3b5203b15641ec501b8c060cb42d3c5a70cb940660db90178ce60e3280ac55904a53b2676483eaa027367c1e58d98a02314ec119500f8c0e0cba806c5fd095618d2805c6770d663c0a348c09b0aae1a42804c133066a0592803c33b0cc60e0a802c09b04da030a801c5210b05400611386490c9a0cbc0cd8fca9fff3f2c329832e9ffb04cc7fdc5f306353fe628383a49fef198c7fac3831fe7188c3a486f49fe3079c172819f0b153fbe04c818b0af93fb601d83a09fd7062c7e84fe98956132a7f3c5f7076a11e27f2c22b0a7d3f8e04880ca9fc33b4c1724fdf81460f6a7eec60909193f6e048808d00513f6606884db051217642a986b09faf02741ed4fd584da026c7e84fd38072025a7e8c3831efa030a7e7c0a7019d15e62ab826f0af13f360548fcb844e3afa2bccf9f1ebe15e27e4c5430cc2128409a85f1076a188c7d784789f8f1a7c3544fc58c461a9635287749f8704dc2fb831a8d43059435080c29f83144c0fd4fbf837212dc2664fbd8372133a7ddc14109153ee620184849f6f15541ec4fb58a3a0ec27d9c13509323ec62f884789f5f1bc43b94fad82961824245463d81f2058a2bec31b043e3afa2bbc57d0c7a15da7cfc1ad1f2f19a41c14f7d8d1e1bea7b8c0a91d7d3dae25b8f409ec71d3c2bd4f5f8dfa1d527a9c1bd09953d160de84ce9e8306e42654f3b8ac23afa793c56b1d7d3c7e2ac82549e1b01ec11d4f098a0a0e7a350c68d0d4111de2f88476871f0db41c74f01831e1cea348c0c30af21a443aa4efb8be21cda778c56104bd3bae31084fd0c4518e601c863884b70dcc12d46c9838e1b22130c1cb04c139ee1b98f6a831b09ac0c64cd99f3e39ea4e9ccd91e7523a60178f448eff00cc778477d89fa3c223bdc5011e011de627e8f0c8eef3c7c737476f897a3e5a3b6c3cd1ec51da61b58f708ecf0dcc7be475f91d2274a3acc2771e811d461b28f528e73070c7af46d38a661b4a39bc4bd1e4d1ca60cb8eea830b19c40c246ff806e3bea1fec5011e050a1e0e4828683a3070c0e8438586ca0e12129c36b04a508860e38220844b071c1124223838e088a1dfc393077d0b3e1b482ce83cb07140f241e3838a078a12ac36b04a90eee1c983ba85970da416542c986d20b2218bc367062d074e0e181d285170724145438186ca0e021bfc36506fd0df61b2837c872b0e541fe43f9872a0fe2200c39508010fee1ca83fa88eb12f423a4479897a11e21ecc4c107b111ce25e84728d4f1bfc35346fd8dfe1bf2348c6ff0d21063e39c818e8d471ce4351470d8e721c3238ac7390e291bc639c87288d1f1ce4347400d8de2003235ec6f10d791a1e37886868db71bc436d467b8e6e19ea399c7370e651a1639b86848e3f1cdc38f474f8ea21d3a389c7510e251d263b7876c8e4b1dbc392470b8ede1c2a374c76f0dd11ac63bc86b08cfb1de433e47238ef21c8a387c7790e1d1b9e3bc86e68dbb1de436e41398e9204e239fc7490eb11cc63a487308ddf1d2437746e58e921b92397c75f0e5d1c0e3af87028da31d7c36846838ebe1a0a371c7690dc5136e3b384da8cef1d9c33b47198ece1c62323c77d0c8d1cf63bd86468e771dfc32346b18eee191a26dc73b09b51abe39f84da8d5b1cf426d418f8d5e063a355c6ad031d) (ReplayFast.packedGroup 6 0xeee1e683ba8c230a7c10e459789f61374015800f0b2e333c6688c6517de184422583b1196518462c98f070d661ae438c873f072a16ec3bd80df0bd63284647829f1935165e2cb83b108961abc34886111d711abe62b861182561842348c12b01b6184469d86159eba3c1a308c0db0b260e542ccc7210d3203fa2cbcd231d2e0d8e0958738869f440437f433d8836106466843138ca2192c188c5c90c610b1e2f2908c858b137c26e83dd075e092e00c83c484430d3c34841e588f63e02032c065082a2cec5ea8b1516f22bf458f81e5057e0b141638b7d067a16645d18597006e2f545bc80d915fa08d45ae8f030d761a5c08080ff03521adc36886b90e7e1acc068853106662bd458a81c506c60dcc1b68595051616f43be83110626184c110816516d2092c3f0869d04063f6413d45998a02165e1568ba6867b2c7c01b833d1e0613fc5d1433d97062de458f80d9006e105435986bb0e321a5c08080ff02ba2e6415c80d9082a10b45ca859b2261079658a912f01b200dc26b8ba703ca2e0c0e880d9082a1acc35d80d10d2e0a24080859b02ba2e542168b9883cb00dc06c8b150b2e0792032cb3b067a019226bc5010b2a075414484d181a21aca0f2c4d70d66075426a84d105121b040f244d78d7e034426b4597846a449219ecafd046a2d745ea8b79163e03641998b15038a0dcc1b685990b2e0cf43088a27055a2e9c1ae835f0dfe2e8c4c08a410d6606b430b80d10441184611a8b5d22462c522cbc23516ba2c7c58a837106e6109c2cb4599846a2d7458f8b1506e20dcc2ca8597974e0ab45be8b69057e04b412288fe867b2c7c58a837116fa0afc096891a850f19f43794251835a40da110c28905160afc188816520661d420efc0df0b360ffa032c06517050776883873a80cb019457e4139962a07141b7837303be077435786770a5a017c119406596762f5403240dd857e0bfa032cb1f006e2de457a82b305720cf45d184ff1e061acc35d86b90d6e1b0c06886970e8601945ae90e7224d019637782e901b22c541b1830f0a6204e414582870442089430a86110b2e0b141228251049e019439d9135031e06a406e433d963e18342e48ba3006e2bd427f8f030d661ae435b86c301a21bbc3a1813916ba449c29684e70a8a15bc2918b9e8273036458a8363061e14c4110822505160cfc1a082870a8a094412780650b2e16643348155058a3c0206ec30f0dde0cf40d88663070a1bec379818f0d62037403285f1027144d61b7836d01f60cec49147658dfa1d92376c0d10dd9092e58a83630496093478051338cce0e12873c4df09de173a26bc1e509ae0a22872d0e501fd287e1b7837306da289419b8a1e97ab2cec8718b1521ce14045ca8ba705460aa45be8b1f040a00dc5ea90c50d761a5c878c41b21e144c62308394a25b0d7415d512b8026008404b511f85d22c540ec837106da085c3af4bd581a62f52873d11f21c62c5457e8b95163e00dc873912b225a0754897c20316d144b62c9842101b61acc35d86b90e321a5c39f839501fe118c2dd512b817200dc58a8ba705462df410281d50d761a04023812900b9439e01b90e3172a036c58a836f06e22da410181d50d761a5c8738b5d00da449c277829d0026025c0a7841b0201439e58a8b69040600dc8718b9503aa1ae439f86b30e32036c10f912b0842164c8738738a2572e9c1538238a23f447c27782a515fa449c11c512985de0bec47f512786de0dcc88b512596ba448e1228b688ef314c43bc43bd88de0ef25d6c1d30a8f3c3c2a34b8b84e209e44814b598b423dca58acb15175a2d645c5512189de08ca33fc67f0d6a07425eac0db06de0dc4871829d0b462f5288fc36f06e24476072829ca23709e41388a26a23308cc11c511780da08ca88ac1790471444e27381fea20714f403c8232975b2c54881850516b22eb2299c533077544464a4910da21a299a887c4e70789443617682f51525440e58a91031db1442e05f8ee8a2130dc41b6830aa20f1304051818ea20b20f41778840a2072d641b88373001e07fc2898baca2031c7c35d50ff8cf61aea776c29d056d2d661b8837316a7147402881fe966b13fc7818f0f1dd92c565a98b35162a2d6487ec505074543ee00c8096a1f31af478150f782ea044287ac3dd0a992d6e01e843907412d4601e83a0966b2cd45a88b5a9e4311ec79050f380ce14cc1de4b51966a10545a98b4f8a0e0e7a59acb35006e2d445a786bb0d2e43a25a7cb35169e4312878c12d01fd2d6e2138b5aa1df0bd44cd4b578a0e2d5a2dbc6b90e7e16da876ca1705ea240a875c437073d3aee2d085ce96af10dc75d4b5181b603645ab90e316a143a609580fea1cf16ec872c4630729438e1b7837121c303c42d6829ca1bf141475d50dd85ea24f286dc7430a891a0e3418084a1b32ab417a8a588d071a0c35b50d7806e03fc77a81d4a1ab14441d850d38b36037c1ca50d19e0616ec867c73f0d7143362ca85ba969f083c5a7503187da40c2865c3670be61ac2864c6dd0de53f4633481b304f23f422d5c1cd0396097a2d3c5ab0b4d431e2f98622a0a300a47d19050a18b00dc0e850c3810206ac0b250c18a0e3bca85fc671037a0fc426650bd9d7e098c11581eb09f142ee265864b08b142e60de83f120614076051901ca16f192c32b85829e2f3c5c0ea50b58296))) (q (q (ReplayFast.packedGroup 6 0x11724b1d0b12135255685c83ef246648ba22ec45d08c211ac2338ade88bb25544ad845d12c5493629b8232a47f194c326835f247e08e41888631039a47d42e19241003e158a925c50323e9492628291f4a48f06d404980c8a48b14541d5522b89ba48aa921c01d0032003c0f68ed300a5490610d821d060a488291fc35f245e14dc11c523d953a09bc51f523b928e09bc482523986be170c7c550979e56425a14cc1cf09f20a647ed52058326481291bc57f0ab608ec120821b043a0c141a29221003208ca90dc5a3243548d60e6823aa45f15b4916922ea46714dc11d52318a1a48be28b821aa45b196c329864d040a47d4915c4df0ad947f627591fca443196c329864d244148a629a83c4a44f01ac03481a4a44b003c00880b6a447012c1d752219efe07fa78ec2811e39410e0c89042a43f0a34872921d83320b8a90dc729088948660108110a407064c90152179d9e431a90ac30907112a3e24c8a8ea4270d547ac52118982432a907c34722fb0a548be478d8f1a0bd43c2520d839e0b9a905c65721623bfc09291590e52116a66dc20f19b5482600e83aea40f072c10b4409881216ba8fbc4e909de15b2376c4c11fce17dc8fb4287822a04cc14343418dda0d0281dc29520751a6e17182e1024207ea166c2cd0d3548160cf80cea407067c0664405880a115a900c0251f2147fe0ff8216a3fb13c42b645c18b8218ba8fdc13f068e0a34196517f8b9645fa8fcc1cb039e0b828fbc7250e7914962868524a3eb143429145638ace158a8f9c295065947c63298657080a17142d751ef807204428f6c40523d7115c2298123075d3cae1ce839908a51ca60e7839d0b5a13e2183c3071e56079c39451e986120d541c451e785220b8a8f2c1cd039645ea8f1c2132139478619b85f323bf16d431051dd816e06928dcc4592372114a8edcfe723b340a480f51d78baa077218bc5f3062d4756104820f19bd0f4e24d83d28b8f171c8bf51d3861206128e8c021239f006c05b51cd851a3bfa8e5c8e708d6272a8e4c12505cd471e1a99018a38b079c10c51c3851a0ae28e0c191091146fe235846715c146f617d82ed14d946ee18282baa373047c20851b7860a08628dac20f1a3146ce1078d28a36312ac24551af8b9a14228d6c0ed034946ae70a8c20a35317ac73a51a78296050c20851a5824a0b928d1c309071d436e86d86b6a343064c267519f835a467619d8750a33706f406451998e4a1bd28cbc0eb0821465609a86a520d10c46329864d062142a67aa85f321510b3636f82cca32703644745191875e02c412e518fa30e01442b59158a31b0c7415b518b85fa24e28c4c04d03f9255622f846512a9021e0438d1aa30f01440fd42d7809a0b5a849c6670362424a8bfc6530c9a45fa8c2c5d7022a3c0216bc2d703f9460e1e683d8a1930f8c02883aea127424c8648380a30304ac632517f896618ba68bc0eb0825022e34288fe810f345c1e48d128007022c0018086a2fb04fc196517b815209728bcc2590ad92fe668983cd17f145de0c8819b019145d60da817aa2e70f7c79251718b2a036414540898202002c044516f81b2452a360c4e109ba0b44360801b053918e60e58638a2a300c48a84bad89fe2eb230ac0350c2941462d59050a17b3da485e507b8ca641ea7c0c0351f0115e633485789fab06cc7ea516d806a07528a9c03703a9441e1b59106a03f028c80f4fe7826e3f9a802c1b3200942c60909152a07b0ce48585007835a401a7d0c1b920791bfe3368fa08da7071c369418586da0612179c1c30dfd063617985d703191d6e210875aa2d701842988222a10f11ec1e350638bca418a102c50d0a1e197206ec20501b906de0db9086859b175c166512f844e44ba8b4c06d00d23afa8b3c0210026031c0b88096a2cb05042445163837213228b0c6570ca616bc7c8515f89d6138c291515d809e0eb28adc199032605f28acc515075d455e32d8657024611648aac04b0349454e0f682e4a13f084c84f44d981b213628a8c2071e2f3c5c02e514f840e2c523dac0ab03491ece3d987b509f141ae0d681b3036220da71bce3b079238da7ebc5550df61c547eb45638ac613e20dfc1bf20d5453603b8483078d15f6098819b0af940260d690088eb700dc3ad514b8b2a0a2277bc5a10825136601b8ef703a90ef623784d907794526283843707493d2e0e186ff1e961b4a8a3cef5228543c606d90f08b7710842dd5145a19e07528a1c03701fd450606f828a8e2f1c5c1ec4efd8d2604023adc5930eb63bf289fc93d04de244a89ec0ff0eb71d6c2de513b85c60b9414881ef09f140560519014a2730f2c0ad89a29e6f3cdc22351379de6032289acf63070944c6334837e9ec73d8c37c503781ce104a79bc39d1e6d3fae25080810356198419d82791fd640da897c60902960cba892c33b0672248a7fac6630be23fd2809d01318113ed60288fb4a1cb0d247bb471f8d2e1c7c87251238a261b021dec06307960ef226cc4d907fd439e28883aea11b04041ff87190d251b6638f86d8867b0cf41cf4fd98bfa12127c0c1591dee3c0a5cfc53d078d2c7e35e8f06867b00ec01e85070a0a0cf42cb4af586c20902520c4d9077d260611d8241068a08ca47fc063079a02123f0c20f19010eee031852f07750d3e0e1834e8d830b440fe46af8d3223a2348c3ef075d) (ReplayFast.packedGroup 6 0x3d02143c663066e3f9c7d790c6834f0a1c0d3925a850f069c9308783050e19348d085db11ae09b446845db834e49bc14385db24621e0c32691a1246e3dec3c98657060a47e40d3926f0bb608ec31f920124991e4e7a2865f0abe153c11d8585043e22444988903122e248c260836b0bae42a23c1c64d23422554143883710a2210419d906b109e49bc0d387930abe2114260865f10760dac3c187850aba156c2a786570bb60c143cd84f923ce482c41f8113109204cc2f991d68f272554420926f0abe2114260884f0cbe20ec1b587830f0a069c2a7883d1f7a175c92a86f30d62432c2f8883f109615742ad86530bb60d1481d42878c9a4684143879308d649aa3c9c28712aa11ac42e428788d60a1a31fc1a724de48dc2ad823b0466006410b8ec7244118ee1da8c428bb748dc93243db839a08da143c955243a0f6c14382e924de25542af9061102e20640d3864d0cae09041a2923724ca3e442ed8a77113204cc516836b12aa157c51d84c10352069c52d81150d5208ec3748ffa8bb70ba4326865704da0bb444c8a1a850f25541ed921d24de157c830881712aa28ec26088190352069c92f8241068a48dc9328f910bb60a1c31d863f0cc628b453b8a5b026604540c786e10dd63ea416745db860a1e4c61242878352153c143836b04da29dc52d81330be604540c7906f0dd61cec07c903d0bb62a7414091f115490a1e0d48a2d1446286c1b2828707011e4e040927287b725549378819034e1e4c1ed82e91f7a090493485210afe3b1c7c843db92aa4874453833b0352198c1c086fb0e2a49bc2af8a3b1112028c2a783da947722dc51d826d1531487690e88cca07740ec27c5275a20608ea918c345048118f624f863ca42f150c8634fa9848a3d52547d2171ea921de0c984ca8c6712cc31941b790ee06da0d3c1a7151e3ea27a2c91304da24f2547c1b9011e3d122e3ca8f1529170625985c70b823e427a2c21d060a0d7411c924d027e086c9188f44a237446c93a8a9aa4ef06c40d488569497133c1368a4aa4eb09b451e526fa4de19348d05241913e22e41378880a2fb0d141974fa9834e255487d9240942f45f44544877942e09e443b481990321e527a2c65b1e8a3ea40ff5273952649c61368a38a4d7266c1368984a43b29341368ab0a42b194c91c92631f2147fe137885494b303c4208462f895618ba50bca1714b1069e32681a723430d4490a4eeda4d608e2447c3451dd91e86138897e8f37194c32b8345051a487419644cf955e09c451741a7834e195c93785210afe133c3d091f9111e3b1c7c888190f3611ac3d1479b84da1e6c23187ec8f4349bc2ad8521034e14344aa87a0912314341369272899f49bc2af85210a1a255432b8891099e49bc23588909d8f193432b8899a342479a3d0c6531d8e1e8444c4ec79d8e085a44cd0fb23fd22462af855b0a42069c286807b12aa194c32b88a7109e1e5444488b70f260d940d88f910f421304051923910ba233419d889911221aa434f8165094222ca448c113022a479c4484899826a04cc44c526386be0c42882c35d0569223e28685210ab6157c90541b7911a06dc4474fbd9f7a441417d82f511193ef6453884f05da224250bc271142d24a62f885f31251206640c826d0fed3b9e0c884cc902f205c13687f49433196c329864d0cae0d7c11c8631039a170c2b185371dcd21de1368a18836f09bc43b41a78c9a069c0db857f1f791e861ae87a1047106de32681a7036e49ba8bec88b04de232a3d0c1cd222e45f427c41a78a1a195c93885210afe157c79f81a724c63dec939826d0f461e847c8846508be24cc8f68934a4e7157c32b879b0f323e44232845f121247b44855263834e49c42bf85210a1a11ac79f855f0cae1184931826d102e206455284671f2247b454e52638abe195c3fa87f7148a3e4423391ed147d069e938855f0a4214344aa8657034e213c267c7850f063e44232845f108e47b442441a788d61934938857f098e123c26781a71e7e157c290807b12aa194c453879310ba22243ca88b71f220ba418292391122233408a833b0ea21bec3519107201204d444cc89924c6231a938c30924df2554936cebd08d62e2a551ca250a8628ba521ca4324da220a521ca4304e209b45514a43945209e4521526d914209bc46050c9909e3dee49d826d12213af68648ebd155a09b45244ebd9d7a3dea864d0c911912e2e9368b8b108209bc41d526d92722134136890ea1933af4453438d84720e340368191219149ae0368096804700540118096a1f7003c87d51418b2a45022e0c6530c9a1702934c345248208ec00c924ca4cf024c92d52658a421612469c8d705de234a48ac92305de2452931c345207549861af8240a4bf0ccc120525d8b860a4415a51ad8cb603a607491aca4b70d7412040cd837a02ac1f780cca4b319a41c0525789da13cc2b652558cce0e028fec39923f9263619b898ca4a7039c08842c9822a0b22928c5150765493e1378a38a3fb0e6c8fe83e781560f9a917c9930a8626728dec0a700a5436601884d6a193194c11a832d2499247648e82ef127142c68de90d89e8b013491049558c9a25547a24adf8ca608e484c924c92ab42e432d864d0cae25540498091011a031406383ef1ea648b491792410436139c2798537003601348649097047206941a2814d0952)) (q (ReplayFast.packedGroup 6 0x5d48158097043602e413e856f0a4504e606f813925314b761ee83c4a5b72c541228b5ca5b314c42a552d7838e018433b51458a0245143f952d581b610841ffc59307fd4b4e01d8096828b051407952d18ce6160a967d173016a4a4a966c141037212b40bf52cb86e615a432e52c9836a024c0c052c786120e2a962c511075549f62d084310b9d1a9621b8b4e8293052493e46218d4a1882961c1bd09913d76862803701b23d72550c4bd097e2a8417d895ea5830c0c1c552bf8296182419647658eca17b295ec4e509ee173a829c49f20a618f295dc5030b9d4a9e2138b2ea4fb051401451b188464a9a7f9cff3070140ce81983809fbb19b493e4ee782963f72302c66d09563b9c8d846018c02181427c52b9a49e2b2a95bc501083a186c3f952b5807a0e92959c6bd234948660089218a563143c2ee84f8a55f00ec0378096a55b10ac1cf52ab88462e6a954c3a308854a9e2138b2aa20344041fc52a584862d4a396cb7b05422dfa1dbc3b70e5a128a951c01b02214a8626084bd2541079621781e4894712f425143f9897a12fc2c983f88947185c25143b7898212f429783b6a543018c1dc529f882a0e82252c15b09490fee25e84bf01b60fea94ec3b90e5b1c04396529b8ce2131a94cc59b051119be3378388a52f186427e8544859b035c06a80d905992e7e03c8b9ea527014494952959d8207fa949c51d075d4a462f08458a09f139c26f8526863717dc09b8fe7209e0c6a82ac1331eaa415486150d18a024342833c13320ce3d52946c54d251a0f12947c5a90b4a1972946c0ad1d7d4a2e8738511244601442c552898a2607f2943c59f0b3a1972942c2151f254a0e082810b1f453c7e0518f1ea50319c41f88f14a4ff0ccc7ac527d8966131a53ec279150d16261f6855f0ce216224ebc9d704ea29f2920c04f0761272693989c910e209b44f5511ba236490293dc3ab248a49e628c865ca4ef497c2945273a4e609e4137885ea4e727041388864a4df3ed4131856b248949ae4f6887304f2284277bc4491dee1102934c04b07593f5e0d983828d9706cc3348fd7070509562ab82550d964996332857a9efb3df40615263806e075477a80faa4bf085c92bc5130a4548fe2748522a41313b4904523d89d2488a91cc2bb0566168c14e43c18a720f0283cc2750aaa15ea25cc4b90c6d405632986490b051b3632986490206160a0c5d117047106261af8636830f19a42ab818704a606240c59078830f1b3479886e90de60c6c0c38f968cff405480e87150d9d040e28f85211e5d03f605f867f00b90016081800501f943fe0e18207008e43fc0e85237841e46923a9c3b50aaa19842a184950be215cc3a986f10e2a11e40c583d8a46325b44bc826f12e1487606d80d91bb525be19b896ea41f0d447ac520b92e227bc19c89d4a403272c13789ec8eb714043ad452b84e214aa81dc537207528660ba8a18a3fb06bc93b44058bba10128d8c5fd236147c62fc9238a3d319bc8f44fdf8ab23f7a8d2c4ff22d9463e301920ea30f17948d251738a3a461a29ac53522e51c5e26087168e3f036c38f45178a2e463a1f1c3e322b1479e17b82f912b5475613a826f1385353e6a791e723aa2a4a8f3c2f905fa24ba266c1bd0999475e2f58dcea3ab0bdc4a4517f88fe0532570d23d15c145e60d88574a2af099c51b515183321222815c9bf12da0cd44e04a3d84ce09d451e435586aa40aa89dc0a9019142a669982071ab9223e8ea888ea0df23e4476826f11cd15d62ba8a868acf0d7c2b38240a0c30a347ca503b8a2e45e27d7c2a305cd3ea606c86149f3f14541f1856c9ef73e5c2bacf5f0ae914ce03385329d8f27144f2826f1409353e47789fb05f62782529c2bb14a60ad26a4c2bb05a20ae2684c5011ba1337e684820b0422337a684cd09040e353a621c4ff1d052b7e2ca85bc94b736942138c78943300e42179252911f33cc1038d488fe7164c2de456794b6159c28692630a4d159e2b383f10b09159e32b8567018e1fcc329864d06be18c42e586350956170c8dc845c8acf3d24447856724ae47f4046926306be4814821865b0ca6193450c8adf1efe46f47ed45678ad6159c8fe8c42911f196c28a81bd1ef51fce329864d073214541f1915922fe00741af888f0c6a47dc76347d784d6240a3e7c7cf0fae205413587e28faf09d413387f28f9f1f5c3e7826f0fa53dee9029043019e1ed49114f63808e45427a2c5c91e890c46329864d0c620c447a2c5c31f21245e19a89169d8f0eac8ac8c251d8e11fc8ab4e799d0e106473c4ec7a2b2309400d841094b316b452c4e6589fe075252dd0b90ca619341af86310b9648fc8f28a5b111d310e9318a18986b19a47b18f9e922f04cc12848d3922e0bec4694c258cae14548f59244950f19a41c24a6f85de0bec48c4a5b8cae3cac22e4a5381ca04420b0c1a902c115d6334857494973d7c7cb46418c820c6a51dc30523f244ea4dec2a5007d2646114808d0475262e113813f06960cba143c495050d2556113834d0471245e4c582ed11c522660d881ad11c5224611383450471223e1af86530c9a206631892630b863da240bc92b05da294a3cdc79b066e0cec4c8479b937a0cd45434793911e0aea3c1c96b05da29ba3b6c26d15390f7e29a83df0781133e5258279099d18fe61a8e650eda0f3c73445db895a) (ReplayFast.packedGroup 6 0x375c03d89538a9a08ea240c4e909c2148a1e0c4810781247e20c8de0903314f411d436386c60f341e78819123e16646fd8b5b1919247e6448b5b1bcd20666f88b5b1915166616283dd1db2003c008910f075d0d8e1e6836300223b642828de91bfa0b146f945978a0e3b621b1c597079a0f3c1b184e70b3210ac6f88dfb1032379a2ccc36309ce0f342cc891f1bde379440cc8191dc1247e09580db06c6165c20a83cd0c2a33e426f84e71db233ec40cc00f0f7b0f741d745998b2e10546fc80db10310d8e1b185970b3210ac1e783cd0f7a37bc1e283dd1bc916661e783cd06c61ef42cc8df086c70f341e783631be237ec2ccc3c507ba379a1ffc59907fd0d8e2cb80db082a0d8c40cccfd025618521b1c597086e0f3440c83631bee4b746f5481999f64b7467c45978b2e004c1d04597923e206407a807b1e120e7c5a783a10b2e380a40cc95310320f343668f091be5254e1e78f091c0d247e40c83cd079e109c20d891f12a61b345a78df692a72d3c704491f969e381240cc4e1073d1ef66fd8ded210e37e2366c47b08211aae0f382628bdf04cc19c816486b712648ca435586aa21d413c89ee86ab09d413b88a8858305fc5ab817a838b03440e2859501b2136c33b81e122950a1e1aa8967058247a440c835512ce0b043df87bd01521b343558287127609d447d85c921790a1e14380a91d7e087c48f82c10d5618c431b893b0bde17fc2fe848f1256259409b824100f6024c4718f8706b6402248fc66d05812066160866d050e0dcc16085f9250e18c4366c35f05810d6e83a869c86ab0b043358fa70d9a0d7c40c85130482247c49d835b06aa0d6487d830303f9247e36688fb04e64a04427481985820d7c36688fb1f3a162c4278273032a405c49d474d89d2138429346cd85820a1c3df87bd0e9a065405691f1205e0fb4366866b1f4e147c801822b0a7e3fa41e1474d858219ac7d387bd0f7e14848f890bc85831d344b592db0e9a224449583671032213c4b582870ce2483c2c3893b12920fb433181b304e60cdc4a988fb098202747218e4504be079c48f823b00f60d7447192170266402434e869f0dce19f437a903d05820e02724c5a7053939164b5920f12760cdc4a4821f1f9a25ac471921720a9390e3388fa70a42147c143858707da4a2c4a9920f12760cdc4a483730f7e1ef411c821f0456153427c92871c92390c30b83b520aa39144b284ad11c51d3640c884f12d61d344b3920f1276198c0d989491d9e3fec471921706763e248ca90a3225e25927fdcffb109d400e80184f89ff71d347e689669d9f483c7678fcd837240c2767c949109e24ec0d9896b0cc6238c7c49217068a428a3a6c2790e9920664b5828701523afc10f928112ce3b3c7ac893b1f9a25244958337248e2062767c333050e02a475f821f1f9a2524495835d103325ac47192171eaa3b3c8154287850e1d36907893a850f1d34199856112ce15ac4a9854f0cd20a1c42782790366027484a8fd725921bec38a83d9079a2522143c2870ace25aa143c2871032238a143c56112ce15ac4a989490a86194c326898b1256176c14348198e9a15844b389490942150c40c8345125520662b089670cd21d34199854f0ed7431c3b8874f0ae51d362b089670ad6254c7ac893b0cd220644b5874d11c6226419d9299129212847e48965225e24ac85190c700f61dac3738ffb046d4b2613c8f7aa53315844b38819253225aa3a6c56b12a615844b38f59127620644b586530a9e262c495929912920cdc3a68279109e024c7d08287850e25923a6c74d1ef625940d984ad02824b2442748198ca619343df87bd103147a6427827904ee24ec8f488faa5b7259c94cc543129140c63388f41206242e44a4848f095a254c427809d25310f5e81483d6a53325941da92db0e124a6296dc3b50e1e0f5a94cc3d1245f01ec92d521792d6128447151f38152491a8eac345225d423685889669f03036c7c084d52119465e21284231909462e58a82091671455e0cc832ca24f198c09a849904a1425604e8fd0871319cc1c4466f8c0647ca1acc3590cdd40ae33092169a7f02a48bd8ebf034a15a48c44bd5816a2e9e94791969747084469f47ab8f561e9c0144b9986ba4b22268c0df09a24a625cacb9513c228941358a90972b47548ab89f8971f13b4272852296fb0be48c54b7992ce0bdc5564b6989ba0ec25aec4e721292cee8319173230d2bf61b986710ac2197250fc28f05bd080e7c8858282732da458a8209040604e4032823905562e8c59d84ff027208e4101806517aa2de45ae853116d24b6c58a8b7d057e074c35982b10d8603445d382230016452a101cf0d02732da409c8afd017e287c5b48b1504062cea5c1c4ff0a8e469250fc13915fa0dcc1b79103171e2e8c59d91a5006a022e04586ba82732e8c1b9836f22062e3c297839316d22c5403d823517aa2e0c59d806516f2080c27f81d30d661af40688a1f20560f245cc803114322e542cd8138a0572da458a8203174613fc0e986b70e860dbc1b68bad0a9609bc306861d173205d49178a71867229c250fcb69162a2cec101823517062e8c27f81d30d6e1d0c1b9836f22062e3c297902b143e152a815cb69162a2cec1018235170601ec5d184ff03a61adc36880650072449c26f84e700da0dcc1b79103171e07641b683c91732)))) (q (q (ReplayFast.packedGroup 6 0x7261cc839d08aa06641cd8f2b0ca212342358830813f0e5c1cd83b50fa2027a050c3991e56195c1cd839d08aa067c1f5846b1041027e09a84bd07220034393872b0e261bf4353901d013a1e2c3ca878d0f1d003609a81c90e6e11d432180df21a61c5c390809f014200323fec68b0f9611ac3cb84b50f611f2e41284b50f951fee41684f509c613c4275846b0f651f8e19d81ad0cce123c17d919f09521bec37a881d10521a8c3788749026a059477d83cd20d11f1625a87c48fa7150c73c47c5904613d427184f109d6119c3d9479d822233623c8cc33083230ea344c68904811e3e0d7919f24aa0cd47e588068d8b0ed477d468d87320e74163879d08d61ff2345c46708ca1efa0b1c1ad026a058a344c689054a1a2a344c68d0d120ccc7c786c5056e0ba41ae835f068a0d443e3882710020f5c0d687510edf41dc81e46c59f1e1a243d8868906be13d4013839907360e74412846310460b1c14e8ee7068e12ea346c2a70d170e5c1cc8dd48d130e5c1ce868919b20a941cb839d123e376a344c397073a0ac41538c870836376a145c0df061e0a2c3628f608c0b04fc194457d897e12f420044b7838613fc29790a71e0511be2b38f7087cf0a3417082df0ca2455a1f2c6510c610f5e1f3881b1cc60f9c40d83d7004a005c7b5809687af1e3c1f3881b08de0f5c25b83e487af06bc1eb8791072e0e6c344446f87ce206c3028811035e0f5c3c8839b073a15f4606846f18211a2680988088afb15f40d783d70f22304a2bec3e71036181440884bd035e0f5c3c888150fc61e3c04d836b091e12dc25987c5101a06ac09a80c30d1a1a2434587d31e621c8c34f880f1eae05943b7811b043e0ccc3ff90610ff50f9640480810f890f5e1eb83e710360f942be880a8f47172c31b43e787ce1f1461e84b50f4530f640483e70f8a40c440a854307ce1f1482e8811092a3a4a3e9c1130fa50f9e40481af0fc60e641cd839d187a0ce43ff8ee71cc2202c1f288150a560f9c3c74e619022202425081af0fc60ed48ec8efa987b20240a78025072e005c1cd8c3d102a3edc73090b9012d3ede404814f004a0e5c00b839907e21e3c04b808118590f961cc839b0abe0fb41f24c3d835e1f8c1cc839b0a561e3c61e880b07cf0fbc1f34c3d835e1f8c250839b073a3f244088ee70ffe40ac3b987151fbd06be1cb8399035e3edc0dd881b187a205440485431cb93ede0d781bb035e398e33681bd099612cc3d1c80d08ce1e8a302c4ab0c0930f694081ae93170b640fe41afa41e06ba3e9c399073a11523c3c397073a0434220460587360e747ec41af835e158430243f79f6e40a439b41afa296202c3c7839b073a20240d787ff1dce20441da83f70f0e02043e2834b0c750fde8a5880b0c0a06bc3ff83d710120e741cd8ee710220ed40128397002e0e6404b8fcb096a262c0cf880d0ca2116c40783f71cc51e1e1cc839b187906be30281af07af1e1c4048025072e005c1cd814f012e18fa0d7c78f2296202c404857d10360f5c0d787a28afb1e3c4048025072e005c1cd84b709561f1404b881101020ed461743d7891e0d9c8a5880b013a13041cc839b073a17cc1eb87c502660ce482a8fbf043e1a7437387230cfa3f9c08988110afa097c246865108b6203c08d87fb03ce01643e943d7891e452c405809d20ba20441da83d71fcd3efe04085ee9d270e64749463b844e08da302d14b1012202c40a839707e6181440d85431ce51816404878f004a005c1cd8fbf0c0a1f1404b8811010218ea82ec4ad20b9452e2b58399073602d41f5511b8332064c0bf4787a17e40c43c380570f2d41760a0905ca21f04ec082817ea1470d441818388a12b0cdc2f9857c9a37463415d4bf997f2346a722d2cf1d7d37c67aa9077233d27e672289f8951f41648ac8262944b0ce4547489b9be22894134889aa0eb4a3c2085017a02e219a818c6711e8140be14682e68fab41bc23587d49a270cdc86347d5a40228423e8cd13006a30ba190c53b064208ca3e6c7d50f9a09bc3e8501793c209b44e15003a44e47722d0c5a1057139162b78df904f2219a14cc2e105ca0a6490142779c8a09dc13a88409ff727b44ee833714293fa641c846310d92abe4658273155d227e13a889e9d9f3b3c47c4fcd855609027cec17522c53db682c92291ed922c613a8273116137e644d8df913c13e2642d826d13053e1e1ae82b89487290c75e846317153db62a6825e9dc308ac11c4ecf909a09cc49c4e45907223b413c88f89c8716842084c439886346254dcebd171611a488d48c9a4d6232413b8275114d23264648273155922e645c8a9b1409382664f84271c81381682c854c953709cc54d4dfd84ee09e44f24dfb823e115a51eccb1084632aa513ca3d144e09ac54d4881910209a4133889e9103289c13988809bdf11ec222408580c602124b3c4ef12cd37b63ac8def1bd937e613b8a909be309cc133887c9bdf09a413388a49bdb221c1398a2a9bd30a3c77f435386a63db26f3c5950515379604792189baf15840d34cfd848201b411c415182a2035c0804933a41e24ca093c12701aa450a38fc41b0e3d33ee2af925099f302a4131433d867a0e82646c3ed1ddd322e2f291c8991311ec52c4967845639ea1f0cb9f1e4e0f0a039c07307c20f0a1b1c3631bb20f346eb896707ba37524b3c363079a) (q (ReplayFast.packedGroup 6 0x3418847ab801a28ea2e0c00d0b811e7e00692148f3b00349214799801a258a2b1c00d0ac51e5e00691608f2b0034828478f801a42ca3c6c00d21791e2e006909a8f1300347b44787801a3f6a3c2c00d1f211e060068e7a8c73003431c4775801a3cca3b5c00d1e5d1d660068ed28eaf003476a4029801a00a227cc00d09f11cde2d4847d0825134e30b84d28e4f1654868471399160c2a376c19d0cb91816270860483c3198c0f046c5892a1b12370c6631a2502862ab80a086970d2c3e646cb8676449a364c75924e513b62ee84ec8d8f453c8c546ab8ac21aaa1fec03507f91ad60d98a7c8cf7047450f463d86924182311c00d048600747d1461f86d24612302c4e9243517661ba88d289e706a431e44ed89d247b21fbc66323c10fc6176909284170f5c66a820b19c90f6e6ef836318310d2e00e826704d6204a198c66d20190b0e01890fe849b19c478c41378bae04541b584bd026e063c8c286e1049a0b3a14cc2790d950a162aa828383620bdc20b4237833e09920f0c3371fad007600e81c1a3ca16ac0e59059039a3bc412e81950c9a42b207bc3b507ed0076371833301ee0784011867107e20d7c3fc83450fba00342f986ed0fbe198c07b81c10f8606b41b2801d09ca13cc0e584ed246a3bbc2c3807b0fce195c2a7900909821a7434f86e70d621bd481e838105d20b0c14c87da8047070401141e1838203dc24790bf0047008c91a41c186ba1b8a07bc0f703823dac3e141c181ee1a9c3ee82370dda1f7c3f88669039e06b4099833506be0ae415a80f505d20e0437d86a3038103de3fc86ed0fbe0d2c3e1833b035a08dc0e78605233a1bec35180f7057203d40f087dd06621fbc24c816283c31bb43ef833b035a04cc0e0c15f00f60f6a07bc7f906961f0c30287f1068a1f743cc81cf039603dc3ed8c8b0fd6118c3fa40f78dda1f7c0d6919d0de61b9c7aa903d0be604cc37a87490df61a8c37b86df067619a43c081c105060a1408a861f01ee1ad40b286231dd601848b586c90d8e176433d81e1059d187e37687df035a467437d86a30d6a3e6a302c6ed0fbe1e6417d87f4869708dc0e7834b05d244121a5c7f906961f742f986ed0fbe0cdc11b87f10cd2073c1ae8713057204343cc87e903621d4437a87490c46126c3f242378dda1f7c39387f9046e0cec19b87c306961f7211bc7f10e4e1fe42d886ed0fbe19a40e686050f860d2c1ae87dd0e2617cc30f87750dfa1cdc3a881b30f12024c11b4737839e0ba4159810d257918163f887270ff216c437687df0cd206b439b87ef026a12642f886048e6f1bb43ef81ad0fe21c9c3fc85b10cd20cc43ee81330be61ad4302c7370c410d2e0e781cd0696181239bc07b24691c9e2e587f50fd211a43cc47138a861f92376c3510dc7073411c46b589421f92198c14b06611a9e0e781cd06923e52346c1bd0dfd1a2e0dc84b502f91a2618483528af701bc7e944f5a32e31fa198c1cf039a182419844f19bda2722275c1591f01138e45c8dfd113e21aa220cdf9116227e220bc669226909de13b8ece87af081c5d1439d8dc61ad21cdc5ff069a3e2a1ccce871cd60f3461d40178982005a1cbc6f524a90e4671b8e3e868f0d7c15d43178ace33e20eecdd70b05072638c87570fe506be10f8281062d027e1a2828d0565009e0f391b6804b0d1c82b401f85f6467a00bc55903b900361cc839d001a005c79584550c9621da00bc00d09ea138c27884eb013e1ecc00b8787105a11a44114017801a027c0df83d709e213ac27184f50f660e5c1ce87c9002e10fc220882d0b960abc15882fb105e0cec7084017813e1f2427884eb09c613d43d9800d004e0e5c00b839d1046044407c8cab082e32a2006c00d013e06ba006c00d029e1ff2006c00d07223cac3258025002e025c7a88399073a1154163819f0cae13d4013801f072e42e48af81c91f960a7471e880508d61e5c34587aa8393457c1cc839d058e007c27581ff0436457c1cb81c887230e641ce8f2b0cae0b1c006801f004a0e5c275801706a2025c11a8f7103fe42e48af821b03931f3c6d041af8f8a07240d787ed07ae00342478025002e19d440e80972172420c7a8882b105e0ccc1a186610a86155c3b58802839313c427584e309ea1ecc4168469104612cc25a81c9105d0a2e2cd828a839313d427184f109d61ecc3e487e310590286334826f0af50036006809f88be11843df400d801a009c00f8025002e1eac235881e801b027c27a84e3072e0e7400680a103921e5c3dd87c1096a150c3d885cf1cf107260e4846b0f95072627a84e3072e0e7420a84690b9e20d43e9883281433dac259879708ce1f1a006c7fb013e1a24140868b08ce1a9c3fd86890502027c345846707320e7422a81130d1a123c05081c903520da41c8839707360ed43e8800d0e4e1c4c80e846b106a1fdc4198fc9067606ba345c14f07323cac32b839b073a11540cf83eb03321944246868d06d217442478027072e005c3df87b70f5a1eec33285550dda1e7c19683331f921f04259862d0f3a1ec204fc3990ff63cac32b839b073a11540cf83eb03321944246868d06d2044c1638689091e1ff485c868b0e6e1ec43db87ad0f0a12cc0d5809e8e6f1fec1cc839d08aa1a2c79590b90d121ff43468369033e044c32b82c7091e06a405081c9013e1a9e259846b1049) (ReplayFast.packedGroup 6 0x6a4829401786d6005a69fc3731a7d0b361b482cc81fb00c407e44eb806e13aa646c67119193f9e19c90669fc30ce482a478ba3f21e2a7edc2910565226e44d901685370bf4453414382860a6a51ec10d1fa5262e4c58a3c8a7f42e4011853e9fb322047ec479fa172008c3cf4fd993ca21ac13689c493d327a44e089d523b6278a687c20f1a1d0b8e17181cb05bd3f5e27389809a0b083c682431d84760c741204fcf940e279417d88f28f8312343e088128f6347e43d84fbf891a10ac4094fb799c608727b4d28f08ad248617d82ef12410a6e371829b065d277e76c83a31ed127464e888f285d70bdc175891a92df25bc905833b066a277a4b7c97d12de25c27d7c1430f0d3e8e0d68fa298f70cdc7d14be798f60f345f34fa38cc63fca032c065113d3e6e926801924410a6e117829b0659111e22382b89cf713bc29d8e7b0cb93e66947848481df0244046875715be46f422a80ef0f0d14fe3c2853e8d070f343414f95814a26026a3ccdd1a8e081c6784f9181d61e1a39bc73708913e3e1078d329f17040c32e4f81a52614448c383aa9eff3f3c8734e939d26461a50fca1f0cb9335e0ec8b1520863b021ebc3d719ca082466b4f798cd618d21ebc20f07ad01de03b83c2947728ec14e4e259d8207ea708ce110c3238921c2c1ad07093dde329863482170414085802886ff199c1bf4f73a1b63c0a7b4c2b7002639227abc1d903f23d1658a8f7e9e5f45747974f33991645cc1634f2fa2e642bc1d544b7872612da3efc7df191519560ce8654877b107c1de4f2b8572103c66c4f1b86e21d6401481a501da0b9a4e8c9e505da274278bcee50221076e0ed8f1e9e1f199c48b4f0ba13e4272203c11f080d3bf64fd88ef08c627d208ec28f02393bee46788fd11da1b2c47b4eef80623c5a775cee501d61112773c75906153b8e26e84e90b9d3b563ab87591cf53b4e94983ab22ba42ba767cc8b1d274a4c8314e819c920ada39bc737088939ee28785e69cc7043c08481f3005123963f188e4905b20b462e4e61a52207fa684c4ff1a113916888880b14de24ba405c80b22190b8e2ef82e29c6f067c2a482629bfb015c4394df9a0da162a6edc5df05cd14fe29f84f8880f101c22a4cdd841e082466e48b98a263b0445c47178ab2028c38b4dc580de0faa698d287251e111268bc259042d344e14f82ab01e533fe288929094770dbc32e8f1b147533be32c81a108b1335615684488db333fc69e86d91a6130f608480288db3450436c90d298673b8c3be4447a1c2111a243c4870c15308e5a98c179dfe3ed2608c1d9060a2c5494a4bf5832e068c0644bd595be489c0a64ba38076137c76c4adf818e03140d24a7d8bbe197252ec2e5053e0b9a1ecc49707b128ee30184f8943f40842f084f891ab23545584a1b953a27e62358932939330a461183c9184d10263008408938f03ac7b9480b90160bd452a498b884e109474045158a2a0eba2efc5e30bbe13e2228c1030c6902de027845080e301c405b496794360bb448849638c9e196c2c1491f8eae457248ed17722e9235686e8a5c91a7146c4c543118dc619ac1888582917307f409e8759034922c60cd819502fd22860b8816b0349227e94385a705710a6e14d84f8906b0c145a9483381ca00a230ec6170c3a3652310c1350be21882418c36f0526489c014482fa28e4312416cceb19e233bc1de8bf4905737246dc8c17077a3712414c22f0a7d12163008484904f192c32b8586811300cc34b868501112096858891d21190c7e11d831f0481208e293830b0a1e3eba32ac6550915208628091528e671ccc3a3481f9e1e134a40ec75708a9021601a8084903709d41358a2e8f2f1e5c2c3481584da271a409c60109150c9e19382329023149c827820506de08ca1dec0db02b600cc1de8efc8d07018c341480f853e09020a3c147028600a2228c451208120362188b4e90170bb417d8a66823b047407948098aae09c493248078a4213e2402c7b7212d200e1078dce900312a4838864b09951ffe226847d08fe0f8e32e87cd07c51ff624f87f48f33145c72291728a730c143cc4489878a0f0c29c84888ff70964926459f825e04ac62f459d8b9e1fec2ce859f0afe160432e47fba47e173a3fcc4371e111fde27f81d28feb197c8ef47f3835a0cd48198f9a8fe3099c13488a08fdf4a3c68b47ed8f9a0eba341cf07006a1a0a3f5c41b01fd1fa610a9122877b1c0438c83bc8fcf00c41089144876714441d94723806a4342387c50115bd1c261b7866d0bfe145223cc3a1073e003c78543d9826a0ed41e887090e1e1c8c1ec864308f1094e04e855904da094a3f2c56b06e62f523f1d12511aa0cdc46b479f8cd61e7c2c347dfa2e6418a3eec3cf1b451f2624c87c88fb706ac2508fbe8fa7100c22a46d5a1e61c0436a47d1a3b21b123e7c557082d1f3602791548693392c1e48e4e86270d24117831309f11f2e04a808f0ead1cae8d38f7688ef04d419d84770f921cac0968f988f9304d423b9199233d022e05f8031011648da3e3d0cf03a50006000800701fd1f162fe86308f8719842a190688f8310bc7bc47bf8952132c0c990708a2b145493c400d801a417a3ddc00d12cd180600686008f6f00349584203801a080a0a4c00d029104f6006813c8207003408147b3801a4a0a3d8c00d1fc11eb60068f448623))) (q (q (ReplayFast.packedGroup 6 0x29642d0841094fb05c40b5900294f308446994a6b8c0212324f3d01b2296279a3b5c76b0c6102be3e681a50fda02bc0144a578cd611424f3d01b201d274617a8a4e84970eac1d684e704950a6e14d909e9337119c232894888a342e40118450930f29ac1768a9c91730bd417d8a569137040c7884815864a4412408cd951b26185c6c7479380d2371203cc07913a11a6e0ba8fd28bb317644c390ef11ad014e10b80528ab724fc7ef8904840725bc71e40538f26014c85b9015040642e40118671071e2bf42c185f70ebe07e42ad869b08ba0a448d784f88f630a94120420380a642dc85c80230ce20e3c3c9875f230e0b84148845d235e080a3c9c0531c3519ee14e90e11bf5188e25987a28c17025404787b0880f489c04b42df9c3a38641e78c20858b451441c405380a6141433890b90046413c3a685271f261e14287839f1de63b64305801104760904087c3211021041e40a89e680a719c485c82c500a6158478a83ed2516413c946874d071e008c3af8d4f20c641cc16f8f930a0611741b98f19020e08ec31f8257098a3bac087879485bf0e3c3af874d209e098c33d819f0c460b942ef850308ba043e087901c80a7413c162838f0ce242e4011875f06e2014c28981fb001e0064024898121f606e47a0816b1171014e1c782c50ebe2cec3a6904f0ce242e4011867b226a15fc1f68d4f1f021e4c78c84070a06082c80e909f021e014c26586ff091e12a416f82b5068a27a444d914505f6266a44dcda522b217ac2308a0a85bf0a34152914080a719ec0c9819500a6453c16f4407a09e149c53e85df05c20b941468193080e132a3c9c75f16761172203c6ff22210b1670b83ed21720b143c9838f08ba07e410590ff1b06266c2328fd8858b19c478c84071c2e0fb41c790b9058a1e4e9458e12820f44ac083901c858b1e4c70990e7058a43ec8d544079c2e1d34827857f0ce242e40118527080e1174288850f19fe46e42298cef032611f426544079c2e15fc827874d0a4e3e4c287860b2172101c44d460b8ce23bc49658263044e065426586ff0952182a44dc38f04163fa46c1805722891e4e44d8d82880f19c429385110a1e1d348318cff08a6101c0c984cb085a10bc3c949a193422a2c19a8a788f6f33fc27c87b71ed1151e27f85471e050bf67e791e712660bf454e42f7a50e4aea14dd15d05ee0a6a8aec84105f2213a8acc8cf01023bea7f4cfe910e5455e2b08982a2ab08bc8be514f854a33f4014514b845e13e28a3ceed0481447615a911d05754516476826d11cd45060c58240a26b461c4138e5505ca14449204105820a18e286dc2a519f9266e4f6826d1395041e01c9169012e041c3ca45bfa0c616fa496c5052569207e27f881f03a9239686d81d48fc71f8c472893d066a24b23cdc79b1335449e3b1905ea24b2d6c26551238036426a890c12b192d44462548f5aa1d7141c87581be873b0c041ce81d4a21b40748fb87eea20b14ec30550ff90e64376435846910714346233846511f542fe2fb8e24a17b42e429450ada52642b21f5cfb507cd02de05b83eaa16714441f543d799da08446c2420b8416084c1eb50b1840a13e27c1c5051f0542be2ef82e4a15b461c1d5915d0a320b92853c56b016a099284fc83910e60bec432500fa01e13e27b2c12f1ec9427600c801b22fe1f3284dc019029a3b02849c5df05c1423634d8edc987b03a414e4323864605322dfd18908b116e677291ee89ab16fc26a85b8950b06c45434a81821e30f228dcfb51df23b4422984550a3646220fccb3b03ee45cc0fc81232521266e4cd8a7706722ac21ccc399084e41da539ca81152a0cd44d4498f950a263c54f833914e53e8e19d8fa2950b263c19d83351509420e1a291c2a1032a645168aa923b629da837ca8d125e118c549499b8f36266a817c28d22ae40ba23ac13508e905ee0cc817a8faf41bc3eb890f04ce24e283cc0e900511f5e13a87d6a0ef2fac65783cd19491b3684384ef0d9941b64a38ac308c62b2a3eecc090fba367a4bfc97f1b3137be6f78448881b11ec20641b5836a420212dd2cb05ae096a415c82b190536fe22a84590856192c7a94db3981e36cc1e68dbea0d30d1493a506793aa09bc4df5061894217cc7d1505d91da11ac4f650418c863fda7a8c30b20263d42677ccef143d29f61b88a7c93a33db44e8497fa082368a135c97f04d609d49185041879a30225bec32322420a725bcc22b208127ae5bc88f920ba27aa5bccb7d16f13b1e2a68f70944f289c7634ac9959226924e8cb9f257e440a4bfc97f13310bc64f7826f13990bae4e882eb14ae0bc449949af93ca282419d8976869707041a549959b4a108c6cf498f931e26bc19b899489eb465c27a84271b95417e8eb8d86a0bb0bec5084983a0e61e524bfd23104ce260a135d23104d625fa82ac28d065a1944817505393f6414623588eea08307d427c5033959e2a4c19d89a6a053210c45984631159407622484450952104a564cacd15221f245645017855a0902514c27304d228a2809c351061528a65168a2908c6240a0bdc19302f503f610780fc923f482448f47c389fe4b622d5c4950f8500362d5800c8f77137c3dd500d8cd241e27f0c4a11fc1181627786048f1b07043c6478183821e027a2c47b0856137c1e3802109c210422fbc1d91e8904de2fb81369fe7) (ReplayFast.packedGroup 6 0x179c2358eee8bcf179c54c87531551179e137833b13090c96819846b125e236419d894a83e33cf417490b901720e446c58e3b1a1a2b242e3846b249d01d605580930072023411c854d018a031c7728111082a1b8c3c382012172086c7608aab1e3601340f8903b0ed60c9450c84c3103a01d42f3858d1b8a38f472f8e5d1a4646340e943259b42132c3258459064a39723b5c4391b7e3a546d68325864a3a241e48e908b3b0aac05240ef9ba6344472087c72199029605280ef0481111e371866d0ed50c9683683251472118c4824325a0da28ca052c447014a03bc11c8091015606f485c8b5d0dc60c1415c8325240a033c79680a70b3a445a192c091011a06f485c8481018a130c074829d11220c948c5922d1daa1972223c0a501de42e411c8b5d088e133682180910dc606f47a484cd019e445c32490990f1d111e05290b916ba02ac79280c7018a03bc671823909021b8c18282b901d21e1c14e88912316048c223845ca0db42e4836826f20dd03be05280ef21722d747ca40ef8612029410a834506ba08d48bd80ab01de338c79e80b91e86465a882cabd08d62502055c1bd01560fbc06740ef99c603bc0de848281df02340488ce3217212045c780c5018e44143ab80ef15be439c00d88311002458466c847f1315458685c8ae0a20b458422e4f95a33641e47ca4b6996d23b62689c1bd1e924412052cd13053e0c1405281bd1e9208e490280cb04363f8c8828cd70b3a139c88b509b884e256a689c2b9014a3d2410d80a5039648148218fe3060a06f488280cf09ba1e3c68992c31ce210ac1d240a5814a031c062821b03960fbc949909b048607a43c380e9057208d47b885351adf348c6b78e8919663d2c74b509b84360294046809101260c1406380c5040246e415c8345237a010400d8ec121360fbc94981cb2392207422e84a90885472605c847f1ea6192c84b845d08923b6427d8d231dde470e0958cb2a37b0fbc949808d0122031c06281cb0f0e07fc07584dd103a3bcc775845ca373072c14f80e90472462c0268786a1b3382c69c90d91d71135e75a8e07199634cc01784d69faf194c11a8f70814b41e410d830522ee06f40649295014a3f5a30ec61b0c3a37428dbcdc90c32372a40ac5a7102a19726f7cdef173d16960959076889b113428c85a50bcd44168219104a3671934329863099b7082466d51a7973e08e28cec5ff0cda18c2833c20f17f13e4613a89928b5f070416881f31f2216ba376d1b51b4114ee83389da864f3684513826b172a127473e407580ea1bb429d83269e37072c0288028951746f478d4525a456149222dca8b08b53c6e9068f1aa32f339c7b18d409a1b3bbc68650458c9e41128cace7121aa39527bfcd9721aa3682241cf7f1ca901de2418076a3230f3473342659f6a09948539244a21b4434222518da19e1dea191c0750645462e0d280e916f9462674b8e8f19661ce469151858f0e03226b5c22f04711fbe3f791d1082501866b58061187108c6118823ca2ab079c82c4cfb836206cc42348ab9e3e1da445541218cae322c173812119f541ae83588d69f7f056c2ec43d787ae34161098d049897312c05f8dc0828700840a182329e5724bc4a38279108503ce75d80f29cf72104133883a9bcb379434d407184ae01c2189c49906252df603a8b7c8c6719b431948338c0e45520dac09303691eee0e087ba8f73073c41942f5804642e43dc413785ea04da3e0c6010f812f5620a8f2a9063031c5ea48238a06208a350c1ab0d411a9e3008fbe8a6f14dc73d4621893218822cec1cf106111de281859c862706c423b42918d4e0c4a11bc2910bbe0b943c4823692cf259c516517f82fe04ec0a08412a1df079c8c34fb98f123afa7ccc271112518e60ec8b150c712a2e3258a8a9c573e6471548e791ce272c17d89c09f3317ac75447ab8bbe1eaa555c22921dd26767de80810bb125a64598279159523864b488e1067624e2457c4a91f71171e2e3899290b322d442c8499115d265e55589971339195627486551f311e8613c87a0955f0fd43e44aab892e12845554997892a265a509c355155e284a87fc1e921fd45d60f48794a2d71e540ff4dc59b8a3462570cae108d624cc4ac826f12114586775901ca2bf052453545b78b6e074a8aec03100b945663c08b52a29f448c0fd514b99163cba50bc8350435133e2678a168f033c9c3c040b1a4de02c405a83ac8f031e0494984dd23213aee2168eba9a9b33dc1038d4ca28306542654e059c0a440a89ac8031a75444605f8c3aa20b4a5410d50ff84b21e52877c1e900513cde8778c7e888f111c7d68f36a1df02fc5f6509fa0d6495283ec959108e09e44995079837a44ea20ecd9d1b4a10746cf4ca9990e434c6544d95a0b233e41f9416982d2365280dc1d9162a073412b81e9045241e2807c08f1fd30254014410583b22c540824835906a45ca7efcfb51df22d4a3c0cf2725261e0491e825c9fb346cc6de4fcf88c22b1246ec46b08be23727c0c46b08be21223cdc7e308d61e6a7b4caad15e726ec19d8af29e6f3cdc15c416f9ea60fca0b4c16f02d206927afcd15040e354278ac5010b6e3c0a70cc93b12d60cec4714dfb8eb20b9a6e2c5011d09363e23588d8950f363c5434d95801e4a8a6c9c33720f9363e7af857699df19242654a8b8ca2195c32c8a1e8b43)) (q (ReplayFast.packedGroup 6 0x191e1b4865f0bae191a350c1330d4128a601c8173080d283e0d481ab035a2102505c0a90f19146622b84550a320eba4f4c9e90cd2198c56649e99522198454a49bb856e346c8704411882a3364039cf2108f613bc039841122ce03aa4dac7c71961268628885228f8f32dc6428cd30f8e2fcc634808b197e166466347c7996200ec76d8cd083bb19c40ee45dd922609b4428404d83b22c5487d8049009a2282204c5dd081109967da90a724d20992130cf3b04c21f1c0ff47c38c2e1f0a408d1f52166148a341cb531cc11876408861d236d15962b28682933343ec7e0499793321e8442b498d931a04e24c8c2ab042d26363278197224925f632d864f0b06338c09c4965a22608ca48ec07504391c5e0748c3d0e2e0b6c91348e585da2592470cf550b79234e250902a8ecf40b43b345bb8b2616ea437c8e111a60cd4437892e91a72494437c33310de234c53948e19b1e3dd2469c4670c462682457c2b90b921e32437c86f131a264a437c33b14e1219e7e390c2887f4aa421f47cba1060c2a3e3c51f04391ef6785851304151eb687382151e4e3f023c7c5291f26014a3c4c501006208440ea476f9c1a37ac6ff8de11b021dbc60f8d010b3237dc0458e0e8edf338c6f0476b88f62e7a39dcef500091a0e2fd8fe485cb182c76582e482f71b8c3e5817a86c30d8457a85070b961a0a25cc78924990d861b084b904811c9612b823889730d8425c8fec8e2f00a40f6829c8e2301e411c43e58c960f92385c4e308ce09da36cc6290c4a4a1c8584683812a0e9233fc05710cd19d627f88e48bcf32bc65583c91949171e25f84bd158103860708ade816f067c05b448b88b211543258651091641d22e0c0751dce2b7a2dbd059251516be66d8d428b3b397472983cd185915d626484cb0ce20fca248c24d07e5030e2ba86fb0d1e1c548c180c286e30db41b8875e88eb14c411244738ede401a050c26f149602821f1c5010b6d07c60f8846b247624ba1e8c95312fd0ed63268f76858f0d7c1884221a17221cc33885830a9e42e485b901515fa217c2c2886707da21a42ce886d12c6088443a82c710de1efc86e42c78cbe0dac26083b5092a407c2f887110e2a1cec39285d71f621b1423988610262214c1fa82c703720f8a110d0b915fa217c43388690442407c2d7886e844342e443380230b8221ac2ae8afd10be21a4388870b0e4a16bc4378491076a476c1e8886300f60884429847507ea47aa2d7d0b9004612ac3d68f108b3b42e422f88728a7714443de44e58952100c3df84cb0ca2470226bc92f099b11ac549444784da24ca209cd3120390e9e1d38458872f11844da4327864e11ac2308aa51416099c5224327858a28a473d4325a41e0c2a191c9970b8d0b6623588ce81df3f4c34d8f40819b3b0446940a5814a024c1ae891c814b03340528240819b483c0468091014a033437180751dce03bc56f42038f3638f2077c30b057208e46a49083051e223c19183310405033605282b9019a203c03a8ef30472137c88b90831ea219d418540cd857201d40548891132206ec11c8241061602440638fed1a920a3c16982d51c0a33e44188a8b0ca622bc05840a5819a03bc052807506a20d1405c823b22060b6460a8cf31b6e1a0c6e642d9a1722e542d287d6819b03bc052807520260a7c11d8345220645dc91a81bd019a074c7ca84e709be13bc7128ed9073e322c00986a70826470c8c440efa0f2029603a901306a20a7c06280c7014a142407782d90986031c0628075015642e43ef845d09523bac88642d980ea42e4224832683a745cc8a540ef846a07047eb917b1ee20b642d78788814b08d4046809100ea404c1a8835f068a0a7c19980ef05d201d47f680a50856031c03d8ef309ba137c2728ee715be45340558ef9091e3cbc254914f111e3bf44f481d31df604ac64041d3a17209ac29d8d6f035a4024137869f072e2842052c075014a45cc055914a814b01d477984e51dce2b7c26e80a51b5a3bcc85c84e50fae016c0a480412392110a052c0c7057a20c48a780d31916223c77e80a521b103be11a8f710a6a090c3c08d6e819f083c69140a5a1720294053c8f908d62842052c54312fa283c24b84d680eb02947e6807503a60854052859d054208e403c8093011a1b8c01c81bd019e029c3c78a8101ce03bc27384df22be111c25d92c281df3d24049904301dd074e03a80a50b3a08e4821821b0126023415083050dc606f46898f4919ae139c54080ef899a445c95f90e5097501d606380a5018a3b9401c80930222167418282a106121b8c3c38075042a338c85c8b5d0dfe02ac0468239043e1054020820103a6286425480ef0f360c9444885e711c211ac7b445e78f360c3479e80b90bce465c70c845f0e2e3cf477786d88bcf11ac2f38af115ba293455883b504de19fa2f3c46b0bce150c6d147178a8644fa077cf3d21721b8c05c8d8b1a1a11ac0778511123e02bc612813119f207c471f876b14da26ec5568a4915de2b6c1b48115035a0ed438b476b8a8629341378ab083e34ae454941d3818e1bfc79e80ab0a9a105402080b9099610fc32683f519f2445c1868fad03e20c9404381d30d721cfc3b58da5232e11ac26a90cd0c3635f23b5c1d30d6e1b4485c80b90ed6238413f846b15e51dae0e986b90dde02e43b5833f04de293423589128ed7) (ReplayFast.packedGroup 6 0x4ac002812701ae16ec0d58866822300cc297815d09fe01740258e710082003c009802b007232b478184070d761a5c088803302ba01740258041007239c4009802b001e32b427f8f030a5e101c6568f030d761a5c0e184c316b2390c26281390ffe396a203c6b30e0204e400580db1cee10b4721846d08fa0efc1ea84c30a2a396a0e1c4150256450a088ce7702561faa020c04b03863a14738813900ba103c0208cad087603840884041881e057427f804b00623c0c35d868103863a14738805d008213fc0188f030d761a5c095914301b639dc216840701721bb42dd40418096070c7428e71027201740ae84ff082a04ac20d8e77080e02e406380c51ec61bb40758d5322ba072c0208786880f04e48958b59098a101c2278e5a881f057427f804b00623c0c0e1805d02ea32b46d08e850d761a5c2078415029e083c095841b24c639dc06984ad1c85103e0a783b08387012c0ae81c3195a109c207814f1e9e1aec34b83b0881f057402581c3195a109c27f82f30d761a5c20780b90dda04ac2dd440f8096070c0ae805d1ce232b420782f30d661b0c04b805f00da35a423a830d0d761a5c2d88139088a23a406c8ddd0c0a4384222912b098a407428d8406881f0bcc35986c3012e017c0368d6908ea0c3435d8697027213fc2628407097223a473b80d91bba103c870851b889e418a0e1c033009639c402e815d027205d407090f7085e105472d80311cee164c27f852f1b421bb40ea86b30d721b0c39f877b1c7a08d46b4878100ce088c7ef82451aa5012e02e815d09fe012c5ab8b5b1fda1f1c21581c31d6113de07091ee838704ac20d81c2872b084486b41c381b6435c5ab88028097070c02e804b072a3fb42158e8e876304ac002439586920572025c1c302ba00ec02e84ff1de63fb426e842b072a3ed41d880410032012c02785d3179e356c450812b040e025c05c8eee872b01747f6842b1de613840e1803b16ae057427f80331df20d245e7812b072a02e448e8ed11ec6356a1cac12b084e0bcc35986bb0d861a5c474800501a603640a78e03012e0a74036830d1ec235ca1a4c4ff0ba5070e0ae84ff00ba2d6c27b8ef31fda138420a842b1992070c2258ef90692164c35986b90e321cfc86983950ef6323c0698ca1068a0a720e1cef309ba2cb40e144f780ba2d6c659434980621f840ea405d80660f240ae8e7d00ba1d8c75a803109ee04bc71782ab06923d3c30c86b90e7e0a8470385950e1e11a478a44f780660f2473e805d02ba3a941e68c4f007613fc28d80310ec63ad401d84ff1de63fb474884dd09c2105421984f71d5a07542c986b30d721b0c38c873f0ef6393c0b982352256025c87d8d7500be0ec423a844b1df20c34869829d1c0d146e5ec80b9018e03147b18ee51aba023478d8e9089ef080428d90a880bb00cc1e48e7d079a313c01d8ccb09ee0e94283812b1d6a109c02e44f780660f241e68c4f1cfa13dc8608eb489ef105401983c9199604ac01983c900ba332a060c6950d720bca02ec0330792057401b805d09fe17d470380c1000e011c86b8d5d1d22080479a8a72818300cc1e4815d079a313c02e8e7d0076030427f84f7006e2f5c5ed852f03aa3bbc35d86b90d2e1cfc00285bd09aa053c2c8858f0bd2025c0368d750cea3d2c2ab82711dbd13de05c84f71b8d01760ae8033079a0f2462786190c1e393c17986bb0d2e049c474800b000e035c06c8e070bfa0172060c20f1b8d017617986bb0d021acc3618e4f006e2f5c5ed82351aea3d2c23a8dc7048e0c6410786eb00ba03040c745fd825a0a7c717415d80660f240ae8d328beb03642ca913c8a6317ac4b5415d9a322d6c0198c65079a30040ae84dd1a462d5c69d8fed085634bc2c980db084e2d240e1844b0a61070e01d8b690756013c02588a1015643ea0aec3cd1de63002019cd250066057462283cf1d3a46443528c451c4e3a842f581c3082a10ac39185931d35070e71385eb025e2d6c84d8cbc806705747e6815d188a46441e78e9d197a349427f85f51d3610ac019812b0d4a3a8421382f30f5e185435d800b000e1a5c0e18005053e056472545f5867a10dc75085d389720bca0e1cd25038632f46f980d9201505760ae8e668b77000477740e181c60384895415d82ba32f46928fed08663a6c21c8e9d087a3a8420a861700621f9c71382ab1c96075c86792b682bb34947f6815d0b763a740a785d321823a822e9c4150c2e0bcc35d86b90d2e1cfc002846b09a916ee0a78b57085605e47508e9b1c9618643ad8d2482bb05746924531872a1abc390415d89fe3fb420a812b02ba02e46db84f7841e08967778007105d057609590c11d4213fc7f6841500762eec5de809700be01b417987391ae21acc35d86b90d6e3a6c29886c30d2e1cfc3a1842b044a088c0028e9d048612840ae877d0a8a135472585f50ba615bc332855706be0d442678ede869f0d3c96a44b98d721cfc35d80370b261c7c2dd41cd839a12e2066c6590199102627b84088bc319b42fe40b78cae02da1d3c5e1074d01c612c8f9a809301240384a8b81da2df253cc1fd09d2072c26e8fb903ed08de0e78236881313a42044a7394f238ba538c1cd16f118260a5860922f929b61828e928c5f497c10e45fd8bfa18ba4f3c5210a3e279a228c52106de0d341cd84511ad61b62525c305013d))))) (q (q (q (ReplayFast.packedGroup 6 0x1f403f86770d264984492894b07ee03fa2fec46b0bd317d41f681f1089e0c1c2078a9314fe269c4598287156e0d9409984c1013a17a42308ac50bfa299c08a86a9031e1a7c37d9009233e01ec9308ace8bfb031c0f885e50bf917a618380c703e20704174880b20923fc48e2822b0bd117f61828ff08beb07c42f7c5610ce2161a1a6c34d0651101e0f387bb0382158420d84070bd314842ef4593835a24ba183c1f1037607c40638309060d16462e185c909f10ca605481c10651110653283f11595032609c81f1088202a406385910b263b9407482b3046a03222e9c5c50b9a282a2c9d13b1a2e024408b45918272031c22081f1015207047b8825d03d2174c2c98ee50b21174e0f884411ee2031c925821c8b270adc8d685918f0e08ea2c7d04903ce345c67c44418882031c0f883078d120c1c8d08fff06a23b348458fd3225648e2220c4411e5615c623588b28a373cac2358aca8883015c795443b818e07c421d844106ba44b4159821d0b46140c392878c891306e425a8f8d204e3fa40c14441842e031a21dc0c7028f085c09ac10524b5045e8ba800c818f045c063852923c6414a063c139022e07c40e08135241e1104054830b248e3d240de9079012202342948ee7111e06940fa81f3028e1e1c4378ee5018e0ab405240c7827209043c380c71dca35247948d0e88130d143b341358272045c90781f1088202a4923840913c223bc17481c1037a41e403d8091011a118477389f5026a27f4346895506be27cc2dc886f01f20db209ac117087611a48cf89f30df6200435189f7093204d2228c5051f25045e228920f087642e42448273022d1226235884288a3414421d4135835a0cec0f885ef02ca275c09a82270c1227da227c89103e110262048972887727ec0f8843b116609cc9078a92887742e4565827503762a4a204cf91134907c690781f087fb0d146b541f187fa07c208bc46b125d005e08b801687fb42e420483fd125d10861a2824119fa35ac27c85c5052a463c7e982b8881342e41fe8408883742dc2034311a17219ac20391f106be0c4493086511ef233f42288f6b22561a6c159821705ba0a72204c90504da210a1fec4cd08d60ff2203c1390cd63e2c2c143fda4e222ca1b8c1390a423b64008800f0ce23c2485c80230a3e2034875843709964a6c0c88193032a15fc1f684890a324a1c837902909f214b43c6837104da24141b9c46114650dc67848437101a10542908ef3074615bc100882d175a20aa125c3dd049505660ac873b07f9050e37184f90466180c0a1436f80a613c21b6cc9f19420cbe2828ef304810ca61138ebf04ba07a4329863b1f5e0cba160c34d233903de24b80f68347089c194819b0ecd06860208d38833b067445c891b05de24ca0cec98712b5065e27f8dcc82730dc409c8b1503b20dbc1b9821b19c608ec8818371162a076410b81390436338c0d1836d06e6067416081a10c9e065c32c82410556101c204845f099610ac22b8f81126a09b4485440f941e47f48354409833a0dcc1b690c883470dc409c8b1503b2068c0cb821b0a0a44da1b8c371033a0db41b984f112fa1b1c162813906de196c3278583047643f48818407833a04ac5888af71662022c592437186e60db40ce813906de068c0cb90b917ea44dc3eb898d011a137c11986c7033a2c541b9910908d60dc44e5824518e50b060ce813906e60db420382c109e23fb45fa42c185822c540ec821a880f258c160cf09027106762048b75080e2c5c88f8b6502720dbc0cb819d06da0ab45b382c102561f8c1208b572089102659c8407162e140436388210d7612e434b8b7121c6464c5b1440796e643f409c40fb81b203ea1ffc51321190e163348384874b372405f8c5086c7016402d8842861f1864187406180c2018c3b58e68810702fc0414221844221c2052d0b90a5202921a0c3cd1e090c3e1878340808704cc8638fc5144a1dcc96b8043031d0d061a09170848f036c1ff423d881213e20e1ca2f13de09a4454418d835a44ca0aec61b19990556018802f18c505463a58f310dba0632093c35f0479044602583cf0222049c3528e90824f00cc0258111079e16643528ea48223012c1e7803302a2049c088815d0b323a947d584391e8a34a4751859308323c1c35986b90e321cfc3bd81551c99057601983cf02a2049c0888e911f5610e47a28d231d1e10647838593079e3a4435986b90e321cfc3bd8e4702ab05dc152836303be3c4c3874127824e0f3c0198427025605742cc8e911d1e11ec21581551a4505761e780331d4a3a8c23d842b1a52055652c861501b20d8a0a8cea90b323a5a093c42101b600cc09586151a521664691411199861664659404b8096312205ecf4508560e9400880130d99017627f90f90e41012e0198599188100ce01983cd008230dc02e815d09fe14bc0258b5b17dd012e02586a518ad012e17984b90d661aec62687010d2e10ac474800b01b2306c52c846d077e0f5423c8c4080830104015815d0066012c01c8cad02223a140e18e3d09fe3c0c35b87430a5e4a5c30c86b90e7e1aec34b84270256001409381510ef613540aa85910b1e17a45d08b9d09fe368437685710b7602f478041c3808200ac0ae84ff0066012c01c8cad1e061aec34b81111d0a2e845ce83c9066608d46d086ed1ad23d2c123842711d2) (q (ReplayFast.packedGroup 6 0x499c08d8609217244143298655a37e2562329c375033a194c4ae88db124e150c83046538362496437a874908d62a0c4d688d315c9193e51f864188d6242231dc6612155186e85c80750a51185605492930f0233e454782270a2a30920ddc9f90375182605481e7060a33e468b825c8c0b0ba417e90ef033906ee54e81bb147d180e3338765031908fe2fd8627047d0ef67188e2d185238a41de8c9c8bfb144c43b8dda872f23741cb88e28273086c41a821c80e704e403940a582720292070c13901c117d609c8a288bd304e478b4261827209822efc1390e2d104609c84108ba704e448e45c1827217022dcc1390db1122e09c848a80eb04e403a45a7827216e2209c1390825163e09c88148b0704e43f74169827205a22b8c1390f6d0bde09c82f68ad304e453e454782722282057c139015d14de09c90be8a3704e489145158272427227bc1391dd503a609c80e889e704e44e344cd82722e9a23bc1390a6d113e09c8a1e888304e444f443b827234c220dc1391061102e09c8ade881304e428a440782721ffa1fbc1391d810fc609c8476870304e43f6437182721f321a6c13920050c5609c9074860f04e472442f182724082176c139244d0b8609c928e859f04e494342cd827249ea165c13925290b2609c87b4840b04e410241f18272169a075c13901d5070609c8774835f04e477241a5827219720c7c1390349057e838840322a1051609c8167021605b43e640c3836609e42aa809d01861ad208cc5291b41031e40d82f0815b04e427b401f860e007c26b40218022008408b401f803e10ec09c81f1015a158400f80c7038204643dd858b06ba1ecc0a28583113e147c40341458ce202b208cc0c7042a07c405681038ac203263388582815b0c1c00f926712d211ac795407d844e08e200fc1190192040c03e90b9060e02b44f481f1028a057c1b381af035204cc1648a5514d2299c8428a610be6007c25f85d50df61bcc0c790cb0dce416a164c119060e01f485c80ad020603240a2815f035e06a44f480c703e245540f38cf90a9e0b2437386e90de60b2c549838105d2163a165c36705962a545448a8d0be613042ea873c85970bec92a42c980fa07c406381e719f2195c8bd821f02be0c1c85c80ad0206032408c8145035e04cc18a8281060a0b820d7c9e9018e07c44d28993135226244d389a30362455417d9255097e17544cf908f0de5057e0a2811900fa031c0f8815f03ce45ec1138a7f08c629ea0afc0c900fa031c0f8811b14a10516064807d018e07c40a2811b018e07c41668a50828b0b2c1838119028a0324081807d217202b44f480c703e2057c4c981b10702262437981e719161b9c0d7917a82bf0b2c1838119028a0324081807d02be0b22165c0c9015a031c0f882cd14d10b260648307018e07c41668a5482bf04cc06381f1233e1bec37986a30dce13cc7aa821f1e4e3dc48bd86570c9a15a40f38a5f0f7e298c55791ea828b031c0f882e921de202a08cc0c900fa42e418380ad13d2031c0f888d9128e24bc48c894b06ca45540f3893f22f60a1c2608555043e089c49285f31eaa1b9c37486f30e7a467c2ea82e921de250a064c30700fa032446c8593015a252c49790b9020627a406381f10236249414390b9128e0af42eb8a6f02321bcc92c411b868a0ca208cc6e703e23d5410f8f271ee224fc2a7921081930c1c26680c9020701f418380c703e20ccc194886e81930bb40d8807d21720c1c05689e903e20e0437986e7019245ec10f822708d6269c5678f5514fd0326176807d21720c1c05689e903620e0437b86df0df61a8c0ec83f10592269c5678281027207c405490b9018e102453f813309e62af40de85d300ea0322056c07d060e031c0f881c1069a21bc056835f08de0c5c120821f03b207a403d8787020623644c983f1134d040e15e8e45217207c408c8947125e0a1c492859324b2175c09986f70df61bcc08186df0d461b9c089811b0596057c7e18943050203d44a2840b0289046615e8e45217206a408a84cd07e2046453f81330205046692c844082071bdc37986df0dce190416740ad860e07c4063807d069a21bc1af83170482079c03d8e4514a2262452a891914ce04cc0d692550df61a8c804815f091e03e43d18a5e80fb0c1c03e8f2b015a040c13c857082070c1c28d40ad860e01f42668f2a80fb031c0f881c10ac2113c2fa807d091e02b40f384070d561eec7788e050336067c01381390a3e14842c088130bbe20546ed40ad80fa123c0f88561018e070433880ad0836040c1af8634815b031c33881f100fa123c2b08119018e07741b880c70bfa17d41f6867103e20c1c722807d091e113c2b081c10a3e02b41fb823b184208ac2a684f90caa02fc42c43f7827207c48b4912b1fa63a02056c13903e2031c28f83710bfa19c41838e450ac215bc0e0928709f21e34296822b015a08ec04b802b1a06151c70e4371818e17f433881f1089e15841fb85e906e208722fec52103b917a609c89de87ef19c40f880c700fa123c2b081198b0608548a0858a80fb031c0f8807d03ce1eec08c42cd860a43ba08cc1f1018e1aac0cf81c103ba14843d5407d8bd217d41f68307089e21bc2078e450bfa2364421892f0f4a1ea448c8925127e0d9433392550266130404e87f30df61bd40c782cd0d461d2408c900900f6) (ReplayFast.packedGroup 6 0x2f4005805d03923c2458541c9817a0174586800b03ca0d3420a81d7160e10ac58481c91606166458041d7817a01740eb8af9069a12f417841d7817a017400590fd16150176005803b253e002c01d83a10016017421581e50016338c1a68bdf17b607245de8599175d017602e800b19c60d3425e8b2f17a200bc095824680bb002c671834d00ba2f7c5a5841907f21c8435e8f4e80bb002c219800b19c62f42005c34d00164aac05e8aff069a2e940058b9b03922e4430b805d097a0c3c253814f0af6075a187c34d174a1cd435e830e83af0d340f28ba500162e6c0e48b910c2e130425e8b8d07ba112456885e115a907261e483b680bb017459081c9174a0d340058b9b0c2e13f40eb875d0d7a2e941a6830f9e9e2cf20ebc5bd09aa16542f5872c8393002c955834c80bb03d400581e50982262c224805d07de11ac569405d89820fbc4a6400b83ca0d3402e8b21084e002c09584c1097a0fbc4a884a91299002e59e81c903ca0cf487d834d00ba2c845d284c1097a0bcc35986bb0e021a5c474800b17422e3429d8b910a5e0efa02ec05d14320cf202ec34d09722e5c1fc8ba5167a00c402e41c9869a2e9427e833d097a05d40bc8b21170a109c30c81d7172e072496a41d7869a0cf40bc8b8502ea2c845d2814f084e075c5af830f16f6025404786e302d605c4078802906e22e320ebc619098212f459e803703ae1d6c35986bb0d722e5c38086970e7e1dac080877b1722002c520433d817a2bfa178c34f15f507965c980bd160a3bcc2828bc6817b07941a68bc9017a2f145a18423094502f60f2834d17922e4c19e8bc3017a2ed41788b42867b10641fc87210d7a3c1c5a141e5867a11ec20681e507720d341b0843308822c4c59584a38ace2c7c39a4441869a0ee40f2840d08f60cf41b084330882128c2cc8baa894707941dc834d097e185c1e785670e6a1cc435e874505e61de459b8b9f0bc2128a220cb4117722c9c2b3844105e510ce2198b5086c302f42158f0917790cf623d840d03ca0ee41a6833d176e0fe4390871b0d7a1cbc2b38bb916b62c9c1798b40867b11ec0f283b9069a0d8419e85990b4e129219ecf09067a2f422d3d0890c961392252c5e103ca0ee403d834d12a612fc1f683ef094a169c45688c50a8623022d3c4bf0b4e2b1c55c8617095201645e68b47220246922d3c081136e150c4d944a5895a06e4677916486c3130425e84bf094a171c56b83ed07de2b9c45f854301022bac1b089b0894b2e7c2cc84c1097a12944a884bd0b32169c03d83ef0b522d6c22a819912ae2514425868b0102237a2d4c4bd179a2d1c1fc884b0e42016495945a7879e2512252c5a716c212943bc87330acd169e22a84530326192c2658b5b16460fe439086bd05e62cfa252cbcd16b604ac59444a3957e100c563447b869a2cf41dc81e5081a2e442a7847b172e0f3c5cd807b0ed608ea23dc03500ba0fe2206c1e5069a0ee41e6854f09820eec382867907f21c1c35e840d1e0e2d142158f09169510361e684c107761c1439884a305e22d1a1efc5eb21990bc6260864083cb0d3420a84a503ca46c45a88b9a83cb10541dc834d0b4e18845ad80e70cb22e4423d81e5081a0f7c2d484c305e119662608b3d0c830eec58f87068c4310542138b211e124a9a2d3c4b9082a2d6c21385a68ba70f345c845a7867a2ca2252c4230699018e03184c1097a0f2c94e84a487732e942d383b91761169e1a6842708462ccc5ad8bdc87732e942cc8bbf00c62e941a684c1097a2f7c282862107721c1433c873107f22f4c2d385d3166518865ef8505005a0d3425e83cb073e0e8c5ee8b33085604ac1238bd28ba712949568bdc8b4f10cc95a4567879e128a2a7c01f16d5129625e83cb0949138e0ad83b0899b04ac11244b988322e5a237c5010971110635e8734869b2f8c5a6834d17510eae10781d4869b0d345878ce317c10d365d98bcb0b322f040458b76862b0bb41a68315239e13321a6c4ad08fe43ec1a642cd8c2e108c387428385060eac166813f1eb5030e54f8ae301862b521d6c1b31ef90ca688a823a862f007c6d042eb8b3a0a1600f8d9685070dc41d642758356188200eca2709c6090c00e41bb9bae161a0b2c37121cd046e1a882ba81d3007451f8641003b046c0dd8375003a0524054c46f062e159c4aa835f0152491c0de90790cda0cc42d384410a361e1c07482b305721724538830a8293046c19481bb003a0dd485c80ab02ca052400f8abb12820a145594165815206f49238333131e44bc80085d2829302a492390b902ca3afc0a4854f1356236c13a828282cb41e47f680ab015206f4923854d046a0e4430a8e34829302a40de90790122023403d8ebf04ba193432c8f53091e05943ac81f30292063a0b2c1ad06ea42e41758d3f0262059434f86f524b21d44571465981523afc32681bd248e174e25d84ca8653046c0dd90b9138a281447980a90cd206c49238977065202ac83c89f313fe01ec2e98a090a8612847e48fc5140647544ec45d38152491c83c8fed065202ac1af8317252638d2194c97706ea26bc19a895513b1046e32781bb06ea046c19983290152499c4c78241062e02443298a53042a174a329c5c90b861e32304c63f003d046e32780a924ce046c237831706be159c1208091037a19b42d3901b088222ba08dc1bb0c9e))) (q (q (ReplayFast.packedGroup 6 0x4a4000c00101f90b3e30985eb025e3ba41808287122202fc7ea40e39a6e341c1718ee8817b42e42b780bd01c6074435d8697059e0f3c33a8f6709420012167c12b000a056c2508c2912d617ac62c40e38b3e038c69e8c032216342a071c3cf180a2fdc30b8530817b42e42b789b5017a0f3c18e8be4817b2fc48858c9c810f01bc78484151db600ac29083a319c6147c10084310b8a172c12082ad054e085c85c802309f2422c92d823b1f0a08ac2428fdf010e038c69081d10d761a1405e8f37199a2fb447f8cba817b074435d8697025a43c47ae8e00810f27241de83cf1c4101be290851f040242e401180bd042a01bc16782af055a0c241518a570e22179c043832d0722431420a86bb0d2e0ec40a784210f3501be037863f064708ec646854c80df42e405e821506120c8c4c58449065a01bc7b6864f067a11ac1a6c447108d0cf63b688ba865b375c85c845d0ce232347a084cb21f644ac0c8819321ce122a191c2ab19fa42e48188fd2863b185c33a431180d6014a05ec053191a02f494d42cf859e08ea13dc64d0afe09ea187d0b9004615bc306866b01b614b42a242f588964352177c095007d0bb62108e0485c72ffc05f8cf085970c74183427b8376366a05ec275252601ac29092850a3e08042b78e5d1a22384c27f812f0062328c72c81d5084a02f435d8f5d1cae1a5c6ea80050e5214b45d684a10ce909d694982610a424a141c790b904ea079c6888e5d20c60af426285811bae01ac100845d08763c6425484b32256160c80e8a4b05961e6c1538e3484eb14849428261071e42e4026807b252616046eb806b0a3e0804011856f03fe090c8b48e5d1a22384c7de88910fee0c4435b86d104f60dec1bb8e3502f244ac04b85d9060e00ac15b85b101b60fc429684a9085a19d4165827505de2392130d293003e254c2ce40e3803e0c8c07184a1092a237c17d89b881c7177417d88cd04da2932035c0e3125a01ac290928508ba0e3c646824104764a4c171854d1c26167472240e380d614849428241047642e401180e31f6a4a4c2af826105c70a9477f426180a22d4c0108a8081c732341d1854d05d501ae85c830f21f60c3c85c8fd30a424a14034806d04c2038c7da806b057a08046718e5d1a2233f415282cb9baa0bd472b406b8a4242e4011806f00d6038c942851f059613bc2d682e31432064c176864d0afe131a176cfb521721e4c2ba42cb8f8240da071c30f0a424a14071819505960bb4036826121b63bfa176d0b91fa50b2e18790b921f5038e18780390a424a1428f90b900460b2c0cc819b01c601ac2f48f1b00521f4c40283fd0a350b2e01c90b900460fdc165806900da0bb4092826085970fdc3ab87b90052063c77f80e7059602d428c430f82ea40c2167c51f0a061f743bb863f1bae16041678f8485eb13443fb42f18f4247fa104c20f0412316a03ec07d09e10aa616a82dd042d07ee2fb81fa8017002c32340438016010a145c00b0c3d0a2600586a8848f002c33e41e580161ac20efc62b0c4e06920ebc5c30b92158a0c1cce7006e31e20afc1411f7612342588b5881bf151c87d40db8a060b3c27c40bd8252036c20f90d680c7305c8ac400b80c6002c05e90c1171902f605e8b3d1742037c09585110016140c0178b9302be149c2b785810afe2e9410082f5059e13fc27c91530a5a1acc35d8bad0cea1c6434b860d0b9e105400283fb09422e5c2168b9a81bf018c00580df21822c8206fc06301be023c031806d00de00e40059219030610f415482b1172e2e445af8b7b05162e1206fc00b03be1d8c00580630072060c5cb82a9055e2dec06f8b7e830710d492940df9726060c031803901be166c0eb87210db60a2415f80e11e362d520efc18300c607260b986e30289060e0f2800a82bf140c4d040bd8016141c7798062810b1394325815e810701dc1e084c509860dc4204406381062f1c042800b21d61d8c28380630392020c1cf8437101a02f40c18ef917b62cbc7df8b80817b021400590eb0ec6141c0318083073e10dc40684bd097e3d04178915b0c96115c5748aa11701018e0e480850106002c283839f086e1d8c05e8bc7001643ac283839f086e1054406876303060a8c0ef864b0ca2132c0c8819308aa16642e582ad048e0c3c19680630f362c720efc00b086e10542298599055a091c18780631652077c58d4183897e2f6c5979139175e092c5de40bd855a060a041c0831032002c042850701060e7c40684371db600441e390b50476381428985c51f09020e04281c901062db45df800b0ec62c9c3528bb902b60f3c05f80030d0a1aec91b8b408107002c3b180bd16321a940418b2a817b002c26086a5017a10542188063179a0fec38d870307762f72187c4bd164e2e1c5a084eb176d091e25e8b4716562e242758bcc81070f2c00f402d805a020a0afc64902bd02160e48085048e2e6a042cba5039202145d08b930cb22e4403b83c1098a130c1028381171902160e4808517260f745c640859722174c59e84c107761c1c35e8687234a016404242f1895a05040dc817c83bf12f40ef871b16461c0c2cc8b2707964a82123cba5079e153a0f2c7631719072600581c915f21d8c57f41d78b36037c2be41c995fe072420a800b08622c1c06d83fb0e421a6401790e883932bfc05ecb4f0015017626181a48017) (ReplayFast.packedGroup 6 0xacc147900f24b5027e00082e906ba092c13d826100a642e40118f6b05de3f6c04f8d490566140c2e7828f19fa08e492d91571e3600a48089103009a418c0af8ef684f70ba4130813500a509861ae832e84970ba41a9875e848f189431481a48377259c89490ec831b40fc144416b800216120a6c8d908d6269a091c0bf1ec5037e05f877e817b29e444740b7a17225841378934815f42e492481bd07de193485c80b7017a024c057929301be149430a84ca81bf01d410b40af817a023404880c5016e06f41f7850d0cae42e40918b8f0a5212049169097042e090c0f480df035e02ba091c0b70c35037e0de80df01d213dc80e40df882a13cc66c40bd837a0fbc85c913b245902de85c924a815f42e43c3913b246615b204ac42518f1021e125809680d742e401187851475000605b8001003e01940358095013101ae04386710002019478c801f00d6148428f82e923a602ba05bc087217219c405e824b01dd021e000801f00020194043821505d200043388f190a42147c18480af991a42e4011809909da13e4057846b00ae22ca057c949125e23640c686fb0e2a1eec2ad4099813211ac7e740878002021c04a8f650133252422f8942812b061464680010a42147c85c80230ade080427684f90a5a02545368e44812b301c6c48b8319c9021e00080650a3e148477986712172323478c90fb075e365a032c99b220900ae1d792230246037a00cc2470de5000629080651de6323485c867100323c6487d90e70002365a00cd0b900ca19c42908ef304f6161c646802b098a000428f845d0032008c0b5817902ea0ca40bd8095011e0e042a38571103a01243dd831480cb000464683d1191a00ac00085211db60e8c78484370856003c00884a921ce0f0c6d78be719d236c41a48da8805719c4000852121724a6c7a083ed00561f7476d800f21ce36bc6d583cf181500ae7798019a1f6439c6cb4001805608ec043821504820d14702800100ca098415680990b6e02bc290851f217232348738381001e006400d8515029a3b6466c84a90b4a0d343274099852e0264121802b04820ccc11d821f00ca021c10a8001091e375c290851f2172008c930908b060a0d14702859d1db600441908233037616040d2847708aa066405b8a6b04860aa413682cb08d6233442e88b70fa2231a165c26d0486177441b884b0fa22112154d08108d60bb214bc02b047600043b5859d08563c2204cc087061200ac9308c8d005608ec2a6859d1e12021c015823b0a9a167403290b904820ccc10f8dd70a42147c0118099033238dc35382e90046108414b883b08d6222214bc297055229347f08a22855311ac1718902852f23442358984813300ac11d854d0b3a3b6c00980110002019413090b901324894254818f063e0532130c4c50375026604382150a42147c85c80230f7613e420290b9010e08542c5809900ca000425480b3072e02040a1845f08d6257c1ec894e8287015c14340b39f02213c23088c280cb496c015c0af010e0004015808f012a0ca40b8817902d614847798dd72172008c032801b06e2045c72a858113ce404488b81a509de3b542a380b309220c54079c45508b9019604a808f2172008c014832902f205ac7b585211de6085428f830500ca03cc14b84f90f7632342b440f381e60ae2032cdd70a42147c71b811f028646542c0847680571484779807b015e021c6eb851f217243ec895826119fa025c01583050612019415c82a905961484000851f0402074435b87431bae13fc1878ebb0d661c6405782cf082a119423383f11c3238e2167c2cf243a04ac41742cf99460bd465442cb84ea3972032d0b9004619c403283071ad613e2154c2751a2109860438235217243ec156829f06be098413acc8d21cd09862908ef3015e00046eb851f0402395468885811946098485c8023082a336420884bb05c2180429f426180de3752057c087000242e4057869b04970aac67e40af9f9a021a03bc24b0a760f74007801b024601dc26280ae810f021c0ddc6710375038e77c867a817b14847798310810f000404385211de6323413a8216810f08ec0008dd70a4219c493080bd0952021c76d83a30ff2004c15b82cb0552163a043cc8d010d02f66468f09010f0984029406f82563d72000c06f1e12105476d802b002214841d18ce30a3e080485c80230ade021c44d843f00020ba410a8305061202f4071823b06022604167852d079e0f245fd831d188d0c0610a90b920b2162c0ca8574859f338c12083330a3e42e40118f090a42108492d821f07ea3b6c0088981059e11ac3388c8d08ee100c17685dd05c620dc3e4884a85db24dc491831b12610b8e84f85dd04da1bec483890d11a21bc436242cf87ea42e43388c8d08ee100c84082cf04da2934523891106262612167c85d119a1f2446340e38476008c17640bd84820ccc85c80bd01c6319c601812b02b602fc92d883681c7074435d8697059e02fc07184e30f8d0b3e5f88c2b02563d7414f8c1c81c714040e886bb0d2e038c2dd8f6318dd038e095846b06da2fc465a8cc50e4e0a7c1e585991be902f675b8d35074a333428084cc80030e8c85c82bb056e0ccc394852d017a038c0e886bb0d2e00041678eb7074a3ba2167c1d10d721b9435d8697217215bc167867480033264613812b00010b3e16787c718a6)) (q (ReplayFast.packedGroup 6 0x53400284b506ba04340ae400b8016483c497400b86ca251c05d83ef127e155400f8375036a252422f926512861d543a786fd06fe0ba46a78e4521de002a0dac06512960cdc19d8925029a04340da40658522172c03242918312123c1af92130522353c1b28947125e19a400f8f6b0bc20b040a68945124a21bc1c287f30de603d43738f1d05710a461b8884324260da47b5814d0b2624bc1b28947052221bc14c80a106ee24fc48291551c890a464a4835f06d23dac0a69213125e007c2ff8291123239142eb860300ca16c4319429186be497490f863d0bc60a421bbc01f06b6360a1b8d21306d23dac4a4814d0b2624bc1b28947003e00641f7893f0aaa117c4a18c35082e21bc8e68e4486d3484c4978365128e007c1748f6b029a0e1437c874f12920da481c83ef127e155493243699292484c4978365128e0ba400f8f6b029a0e1437d868f10860d7c1988623128a2504249926100f64014787890512aa24921b2d20f04a50c5e497801f124a21bc0f08f6b1295094e1b282530b1224fa129c92f1292199c33890b9108606cc00f83d5013a0c5c1ad82e922661bcc79883ad00f60d9449790b91f4e08ec10f8252862f0c5c1b2c0012172210c02c88ee83df07641f38924801702144a2801f0d1a252c2f890070016053448c907f20c62cec8c381ef03da1a421b1c5570362105a129c843120a094c49f435b803e0064087835a86c3007c455435b803e0d6c893821d1e1627ea1adc01f043a3c2c7b288ee869f140427f8eaa81070f74041434d8a8618ea19ed0c1057101de1218fc0802b0cf400a80390f6100561a6821d042e144c01c81f7007a00541a7835b03ce0d843ee897f1b3601dc6cb4361807a07dc7228d8286b70d3410e82170a2607dc01e800f03fe3bfc7bf434f8072422a1a6c03904820a941a68f0b0416003c9448eff001e07dc01e8f7e869b00e411d821f048207dc01e80150022003c07a8a810216422c93083451b060d3408cd0b902310d36207834f06a60d3417e435391fa015c43a434f919e015c429434d86a6218c02b88ea86270c4c02941f7867a003c00a8011150200e40fb8387217241e41a6801d08ce1f5a1a6c21d05c226021a4c40f003a0d3c50941f78072003c008801515020cf41a481f704820d44385834d15350d3e1a7835312e225e413c885286a7127c7f3434f90c6275413c89da869b079c10b42f7a39a0d141f541f786920cf400780150022042c540803d007203d40fb821d05c22604845823b24c22244207821f05ee20942ec8fbd033a09e446a849f1fce077a17bc039067a00f417b41dd83ba14ec30441f783ee0e3c194875f20b20fcc70b41f783fa07dc274834d06b23ffc1a88ee322390d36294834c86930cf4007801500222a0401e8039030a014c1a48241054a0d3c944834c869f3bfc22e434d8ebe386a1a4c00104390cf601c8fcc865b45cc72d432b96a6396a11ec50904790ca6278821d042e144c0ff4321855e01d218fccaf084e3a1a117c22f065507763bb801e82b310547fc84f4825b00040ee40d78c9a0e32060c01f1b2102ee00f80199b7a366c00c8dc10a0e0c8200ccd9b063e31f40608d85025a17ac6768501006e109c5b783d7044a1e241ca839d1b7a1aec35c80d701aa06cc67186970e7e303c00284d50176006480340c1818235ec14f8d8d063e31f46768427025636f46718159181d0306676831f18fa0364060831f11d231f218fc31f1b790c8618e8da6863f43f46cd431d8a2207c218dc12f2241057e330807b02be0d6a18ac31512b209bc499431581d241f2189c0131f810c4628181f0861f140c180c51303e10bde11d801f2356385c87a8e1285eb14140f840418082333a176c92f12961f244a2408589520212171c3630cfe23ba170c4e709be07c2102c20503e1043e167858100020b842828ed90022338c009832f021e08ea167c2cf05c3141476c801119c607c494284e70a1a0b846ca898085c30cbc28281f10b020814000850f250a3b640088ce3053e08ec1908df906490b3e282927682fb042c0be41fb83f6223a130c1050f66098a125c0331d6507c629380010a45077e130824a834b00ec776415d86da18640ae41959f6a085a024d0ad0f39004e3388001034a004c28187630f1d004e0d28195034a42e400980b5009243f40294013800208a482780130b1611440c282b5046a323494983c51c2616746a74195a1723cec11d8239032a067c2fa41a580260adc28181a500021e3a0d2c013000215842828ce308a20cbc827874d0a4e08ec13190590a1e0814113819b0a9a0adc0ef82f70d4a10c42434013800215840d281f10026006c9448edb00a507c60f888910539069600085612172008c82781a504c6014c0cf8505215d069600085611f26114416d82dd0a0606941478983059e0b8412080391a910b8611a89bc859f0a3c281878104721164152873708b90b2e1b4836506ce293a154c8cf107223f47f088ea852f22443f1428991fa429447c427ba0c63be42038a590fbe1f94767408b993a317c63b8c911936338c5f4808b192a324c2cc8c9682bf150c00f409f82be0ba404f821c84c3245417d89d08497205c53b415f84960ba40af809f216e182c92d415f8496027c80a91fb02be0d7467e823903e74934064415f85d2092c0f990b900460d7411c82290216) (ReplayFast.packedGroup 6 0x496c9308345101e48d411d82ad22062e7c2a68e050a7a37bc12180e906a60bc410a823d08b90d4e4bb89e51412276443581ad066b04cc17e4327864a0804120908b04760ab42a68def191a0072192c01f20ce007c5fc907700de203c1ed40b788be11ac05b890a86430db483b886e84b7096c50e8f9904b629d216fcc2105be385c70a80831c250c7673a8427194d0abe0d282408467140c93b41f1913224ea09fc00100f2014c00983fe824b13fc7b940798a0607c42868511250a483c03c90b9000219c4411830b0326049426586a51c6e0c9c6cb4079855a090428181f10a22338c14282ad05c2140c0f8850d047233f4942851100f214a418e8d95046604fc15192bf0dc609041f98091100a338c10082af1cba34446ea8321194504fe371813f20450c8627f8ee3082a13647ae846b08c229145768ad90fa22ba218ec24119c6395203ccc8d0a520c24281928520b20a8c0f88511055a02ac120823919c601e4408819f19fe290c6cb4317836606b442d4313805e3182183c97104d2215a17bc01f099e128413042c18252329a077c35f01dd07f6833801e81e742e487d831281df0b0427084df23660f940798215048208e467e80ef222d03ce0798637048208e426f82c1222e095c67e83e5236613847b580ef0a921b0415c801501c21a6c3ca841b095e05a2077d11d20e603bc00a878a81e7144c17a80db01e608540fe81e712aa495c270835f223907f672a80f306be08545a9824104720b8417b911681e714a406dc79f217200042bf8f6b24c20c5c06d92850a26140c87d81fd1f8245a47e980ef86be352206dc31705c215fc85c80230cd60004077813f0a06036c15185fd064903be930831705c23dac2bf866b21720e6c1af87c50c4633f411c80ef0572445c89585a1060e0b4c2db80f2862f4984671805324c2004c7b580012172266217ec08102090bc60f5905885db3e3c6e342e3a2de35fa0cdc505063903b60cd8191035e03b415c42d9810a3c244c585290c0a085470b429983363b2204ac0951b3d0a461388a970fa22a9a0a2c145200d09864cb82f11f11096e7628a2104da225a12ac2ab010f021c120422f937645620f7d09100c9012e0258c54837f06ac0bac081069905b60198eae829305747b5814902da126c1a9416d82da05d20b9c10d06ba4b320a4c06502da483c85c81730936052450288f313ca007417e85570a8645e20b9c16d141211a447e416d80ca05b423588fc82db12540b6415d82ba12740b9817580ca11ac479417382ba125c0b6c16d02ce021447a845f00c905b647b816788d601920aec2d900c905168cc8fb2817b080405e41058942467c19d9034810f030c01c808681870414085830902ea40c40858f9d01860b3c10d40c382ea05b4265808f021605cc11c80c320b2086c170823305423b0a061c175206205b4265864d0c96023c0ae81730dc6030c0a282611485030e7b582e9055e043430e899501850576190810b82ea06fc047816d02ce05cc371817500720c2c150810b07ee37ec3258f40828b05cc3718039028a425a061cabf018622f2006c02903d20032066c0cd02b9073e303882882370c2408d41b58cca3c8a0d4c607045d05f601883aa8293052432741638352164a0afc1cf0bbd057612d8536827f140c2dc40a9841231aa050c96104f224d204cc07506150196907815f01320574032835f02be28444f6809904de272c464815d00ca1f6431180a8813327b40af8a110cd202847b5897b035a02641c186fb0d4627ec0da813f140e123c2558a0d02c603e447d413f813202847b5897b02fa06d4503849d1c762d3c31b409981423dac4bd817d13da0cd44ee9023014212cc04c8a06814305f40af806511f602847fd813f096a119c503413f827e06e40af85290fb23dbc0bf8b99011e28f45a881451cb505f60af89ed14220ccc0be8a0706be285447d81b113f6150c24d81e1a0823dea0bec17d036b23ec3468dfc82fb0ccc050c9ed02be28443348a1511f606c4050838282bf42e46fe88fa82bb28444f688c904de47cc4e5409988ce23ea032ca1513da25ec19d81ad0cc6284404c815d04de272c83c801f00f6057c25085431f8a01920aed00701431be43a785770a8627ea04cca1113da21cc7f589fa80cb27748ea8a0c8017483c04c8843001605340328905014207641b2894702ba1be43a78809129105761ae892f03660d944a3801f1f2e1ad4174831707ce3912050c365128e155c497801f0ed21b3c347922f20090196050800b029a06e41b28099003e251c421801907e6483c497806512961e9c82390591e4e096449281e9043e08a42f9833703c21bcc3738fc3212a3fbc4a28fd1095a01ec0be40a181320b8a005d20f125e002c4a0801f00ca252c19d849f200e1bd43a480a10fea2522050c01f00ca252c19d8365128e190c61a40998156483c497806512960d944a3801f127e1554933814d067630d203fcda108f236b2005c00b1086483c49781b300ca252c1b28947003e026403f89491a9e39140ae89050142026c12a8333066e07ba0aed15507e6006204cc2e900ff002c4218365128e483c49786b50df21d3c37d86a30dee1d84032894b0cc21e943d4801f129249942bb80990c8a154c2a88541010a17b44a285b30c32185c26d86ad0d26057417686cb02c601fc38f415d882a)))) (q (q (ReplayFast.packedGroup 6 0x3404c864d224a021a006c00d00e6024c85c920f04d60fbc0338ef309be3c940248fed0d1a430403f8091011a0d2c00f830b014a1704155843305422d6c11c8f33222e052c05782ed092e128405b8af0815f0524125409980ce3bcc26e8049001a483c860809119f23dc416b8235081603b44c1830a80cf0244046806708160fbc48f807f1cb5019e00690b9241e01241f7819900ce0aac1508239061602bc32b8098815f0034024920f00fe06f40628067035e0fbc18582a10122260c0704067810e066403380af001a012403f920f07de0c2c2e282ad0546173411c80c701c3074c72d40c794e233e2057c00d241e01241f780870cae42e418582ad054608e404cd03b05cd021e024800d0149019e85c8073241e003400e8067009101fe00690bc80e7003485c85291b5a0124174800d07de42e4949888f014e024c03f8087119e23c4039838480ff0fbc907800d2526223c85c80a71b9a27842a189ef0d1a01fa043c3ef0122023448f840b0262024c00690b92526223c053804905d201ec33481b1150a1bec351807312ea27c40828149140209440b083330c4627fa039c6f90e9e0fbc0069293111e42e4053855524ca0192024c00d07de42e4294808d012201cc1e284df1db236841f7920f001a42e429480730092024404683c509be3b64043854d003e386c85c89eb0a8608e41af80c6810f38cc3af90ad1cb901ce85c800d0a5201cc860835b1e1600cc0f74073a1720034294920f07de046400f80730ebe42b40198e5c80e7003408c801f217214a40198e3280930fbc29a8ec6801b003403a80790436003403a90c100f20314182807300ea01e40e5808d03d2026422e85c5235e1e32006c21d012203140de90b9042e144c00684810622021a006c3ef042e4a4c10e80af1f6e481c048808d0126031405680e11502003402481bd012602b437f920f1c2642e441281bb1c8a39746cb854304de2352043c2bb056e0d140af403d824600ac0728763007a021c87e80f0807b00f487e8087043500f601e8edb010e1d8c7268b5b1e7e18dc26491630322064c185905512dd021e0438b5102720064371843919fa3cfc961929b0616398c278408782721d8c03a808682731d8c0ca8138824700ac072812302d20aac3b18195815638aa0b4c2ab027302ac092c21d00c9048e072802b0ec6037415580f19c56086403240dd85560ac41528ce301e2066c09186d71a3e356428081d50d721b9470f812f01ba378a091c5eb1c3d03c60cd8e8c81d7083c00c40e580563f642d780ab8a0a0c02027c5eb025e0bfa015c02b1ce214a472a8e7101e232349454047802a1ee2015ce710156385c10a80f11caa144482c922304c61e0411383af009e03946a880470486080400c80791e7234540be86b30d7e078c15e86b90e7e39d473980eb184a43846ec82cd1cde0494091802b186104960958ca7085e05a2072c0f11ce202ac70b82151caa416496240ab9caa0ba40ca80f1024a3c9c11483e91caa39c400c82e9042e3454055817d0d661c64288844b062239d409c8f1b01a6068c07280e71bb239b42ca840108da0f820d1c2e9042e03c40928f270452395409c8f1b01a639c468a85110622080465382c1063a20ba09cce551ce2144407881251e4e08ac1888e7504520fa417482171a2a000400c81f7194e0b041e387391cda421c82682d8824b39541749293042d03c6092801901d639c472a80f105d204e410b8b53057a345410680ab02fa1ae437281a305fe144418891a8834704bc0784139a2e60dba092c0f105d20e3a078ce7101e2385c07580190612000493640f19c2e3454078812b194e00c473880791cea119c235872705423762078c0191caa45cc7af80eb1e7e0b12075c0eb024a032c04680eb01e2064c7f18019043a085c2898e55032a3c6c18880511c2e39d46f4812f0bd60a1c34140f181d6481482182c901e203ac092c07500f239c2078c483043903ae85e8e70815713fc73940738656086a033c05d05460ab403c823900ce01cc182830904360cac12b81a30ca602ac177820281571b8c67e82410472095c0f48099228e06e40e04099812202ac0de91850eae03ac28c407380ba01e48da90d080cf105422e405d81d20c744c58cd9082a01cc02e8067060a0ae48708099225e2962066cc61084e347204cc98b19b21054644805d061201d454d800100fb04e472d405d80ba109c68e820f21a101764c58cd9082a019c15c8a5908fa11fc11c821f0b5a03c45ea8e09063e03a44da8ca518c214bc18e80cd00ba224414e85e506060b441698209081612b42558afd0691017666c831f057238244da8c61019a18644c5841514b211f411c8bd519fa01f42f29083249a017203ec2b921c20c3479e80311e9a049435c856f0dde0cfc1ba809900f9033620a8a5904020c1418487f721c21adc8978743252e15bc03a8a9a80cf0c7c4c58cd91e7a105407482e906660a7c0bc835f046a12ec23f847d00ce26d46438ca51dae31d42ca8f4d063a00c435984c5098612dc361850b0da6090c1228c6d18220332033c98b19b21054074817906be12ec23e847f046a0a7c79e84271cd61dbc68e8d6d072603647a68067063a1acc26284c305861b0c6ab86d3019a17dc1218c1081d3007c074824104760ab466c898b0ed60e62074c327064a007c17482412116) (q (ReplayFast.packedGroup 6 0x60c09586ed13a603fc3f480d91af1017e03c8b571b4100be1558235050e0ccc0bf815d012a0b341aa805f005e0ab403b820702a6037c6414153806602ee087801880ef05346848031040e01dc64180bb18fd01de68480df0176358c1768d471b6a01dc6e540df9ba235948508db91a9601de03b8f4a81773c0c35987010176185c24c8d6721e636ea05dcf030d6e1d0c59a92d91ac100be67a8cf119c23174675871d038e00bc1c983c9029a055c0a980df19ee13f430b86d50a9611c43a086c30e0202ec23a82230a660f5488385590d9e1bac1a781c50631037e03c8cf2812b025437689d300f21fa422480df220905760bf82ab062e367c04a815d19aa27ca18bc17f055608d418b815d055a0d9419a8c5c86cb342401881d50d6e1d0c19a8c83136a1f0c63843358256002a18bc2ab02fe00ec0ac8c7f19e201bc14f8d7c82ff007c18b817f059a338c125417f855a0c5c00f82ab046a0a1c224817f05da3374944845d0f5a418a0bfc449131625dc0bf81ab05d20d141a8818913b2279419a8a08862f007c0ae831700f242848da82cd00650c5e1a8801f02ba08d41558317059a338c01990a0862f007c0ae803d0892007416b8f3b0ce2450206fcda31b4a31e46cf815d13a61bb46bc9289057a037a006c00d062d0d8e0068de4855f00341574361801a3bb2183c00d060d096e006825a86ab003496942f7801a0bda1a9c00d24d9095600682548047008c2c8434f801a0d82194c00d0651069600681a48553003415440b3801a02ca0ebc02303ad0d2e01184888693003420741c3801a070a110c00d04410d060068a0e809b00340264261801a098219fc00d0ae90cbe0068490864f008c22d4325801a33ea191c02321250c7e01187aa863b0034521431b801a133a187c00d13390c360068f808607003484f430180462a02162c00d05890a6e006829a85e3008c22742e7801a1fc2172c00d1fa50b660068dec85af00344404277801a09da169c00d06a90b3600692ae827b008c09e42c9801a1b22163c00d09e106de00681b6858700348fe42c1801a3ef2143c00d21f509fe0068b8a84eb008c29c426b801a3af2131c00d2255025e006809684a300344234245801a213211ec00d10f100a60118028843300344364211801a217a106c00d10c1082600688528407003443241fb801a225a0fbc00d1125078e006886283b7003441f41d9804613e20e9c00d1109072e00688548383003444541bd801a21f20d1c00d10f5066e0068868832b003443f4191801a21120c2c00d11390606006885082ff00344354179801a22920b5c00d107105a6006888282cb003441d4161801a22220afc00d1091056e006883c82ab0034427414b801a21d20a2c00d11990506006888c827f003442d4139801a20da098c00d1195048e0068886823f00344204119801a229a078c00d07e503b6006889481d7003445a40e5801a212a070c00d1145008e006802281bf1654619916e81bb16d47f940d59b060844673407380e64412063caa3145503163ee91048183036c16340afa02a07ea049c35d03720504256809302fe0434832409386ba06040bf910f0c720b92044c1ad0d96051419d83cd1fe900d601a8e4d1c7a166472340359ca200cc060400380061614197802a800716142b78035010202e406280031a56024c6938d2d09a61d1c34280af01be0062001c5850102031405c816b069e03948b686bb0d0a031c0a480af02b6000c62584290111031e04080b901ca1614062834f22da1adc3a180350ade3a9c1a08e99010217bc83440af8246055407280350ade33046318cc5103e26d201ac035010302bc2c24035818e02042c2856f0172031401a834f01ca048c0ea8cc50d6e1d0c1a083231971031e040812318c502ee02280d50ced020605d8585018e037405c80c51a563aac1a782f301ca1aec34b812b084e001404085ba818f031c06ec585217205e487d80dd04ea395206ecce30b09032e21590de818f161401580c70336347a063c4ff0172039401781d50d6e1b442c2802b0a0a03142f780f502d642e4011856f003202fc13f8375018e3c24338842b053e1e5a063c31b0589031612082a7003201e468280010026209c85c813f07fe037418d8839030a451205ccc311892066c61f40b78be61ff204cc35f0e4a194a048c7db003d00f6066820f14b5003600680cb001a02bc0068d29001a03ac01e800d015d00f60068091017200f40068e70807b3bcc1d0803d013102be671802a813313ec66184150999024e5fe8d2b079e349a03ac0831cb501ce00580f90299019e2a1800a8093085c187821c801b00341f78953037a00341f7804922ee059408782ea80930124033821c809342e4294807300ce012490783ef00ea1d7c8568dac80eb42e43eb91e302cd01ce024920f217201cc04c80930faa01d2049c09300e502960888e3281330034033808d07de388c9498cde8127019c0068e1b011b043c16f407380ce012490783ef2172002c039805b13c101ce00f81b100e6029c51b8ab508c22b0c0468f310de644cc565408d803e3c7c0ed81d9230e2992039c1b1003e2a1437c874f00e6007c3e7900d146101d60878d8700cf019c03a800d202d021e00d811f0a3101fe0198e8280e70d8c4e1406780ce0034120406785560ab40524049a0f200360de80672182) (ReplayFast.packedGroup 6 0x14a054c3450151022624b8088815f0b0c0f840ab8a0603ba051c50724f901ee0d3801680870d9c021406180f60182050c03b02b1027611b8322813302840af409184de061a03ac129072901ae0488075010a01ac49b89390ce209342c4893111ae094c0608fa7127a1f444814091823e01d403589390002016447640759266119449d406b80d601d478c834911ae002c048893d0966021449b806b00ea3c641a488d70016024449e84970996131c0c983a701320c440c4409984960f74748407580d6021449b866d127a01d41a488d70016024608f852b02ea240c823892280eb19b449e856f20fe12d40058543092a3acc1678e7e80d7021449b893100d619b449e8753001501ae498811f013a021449b8f1911ae01ac49e85f101ee002a035c56f1fba12cc0b7404799fa011a00bc0a3012242dc80a8017047233f40358075205e07ca03ac0a301320cb2035c075002e0264051809100d60c2a054c66f10660762035c24119fa08e485b867325a2428c2ae80d7249a0a8c14982950a1201aa051c0a3002e33f412082e505c201d403c80170472090488b805fa106017a051c075002e14a411c91c724b6042c03c82e10f96445a04cc0171eb2005c1208ce300ea005c12082c7047240540d2830b23f62e8c88b407580ea02641348065002e09c4053838908d6451204cc0171eb20264032846b0589026603a826701320464235811e8133005c7ac4075a39602a444780a3013205840fc8074815302640b091cb002e0244051838903460be406d81c1041645cc28980ab1c3a0c4470840a38122472c00b823919fa09040518ce313a601e41208cfd1dba352409a82e4814719c480a888f019202bc7ab87fb23f60a1a04dc287048102668e58273002e3d6448180552395024600b8f59058d005e00b8099013604cc048821103560d441af89c1017a007c47382fc81230d4404c809b0122028c136835f0385026e00b835106ba031a04cc351002e0d14054409186a204cc2f980a30356005c032865f04e2029c04d826d11da32344f185590516273c04c869d01210266032865f0dce032c81e85d505021f7c04c40a3802e0d441638c8d0336028c2ac82c904420d740638345015204cc1af80bd0be6080c0d680650cce0ccc0b5829b06060a2c37d86f3041a441c06584630226174404c8a5d22e6144c2df401786a2016400b835f068a0d7416c83330396068c0e0823d02c20be48cf86fb0dea1bc43a480b70c9e033c6468085032a074c362801e819f058403ac45f02d1005e1af834506ba099c13481c3060e07dc08c865f0be604cc06782e70baa09a413382d9191a06141338341002e01d2067c35d04ce0c1c1a2826903ee04cc1af81c30be6046432f82d906660d0403a80cf05ae3234042818501c2028c09b814116760a7c3ef40cf8cbe0372065c5f306d61b9c0f282491ea9031e4b6897104da082205ec9ef139a09b40a540a993aa26fc13681e28133041c10c409586c20902041c005034901de09a836080eb047c134890280db0604235814480d3095c3c6405d8b9611747b5802e808300c4189402f800a08e402082870b86172403c800500da073402e86250c52091c17885e5045600bc02fc0051eb20c2a02ec06d00820a8c2e185c900f2001402f90111eb2017410d871280bf19b431a405d94e2026418540418b960a8c2e185c9000a439439581a903320c9c3848022805f33f411c8965043500161ae8235005e01040028ce3043636b41829158800b01046d082ab008200bc11a8287066601ec03c82151b2e080479e818319ce075435d86970d661c043618511075e0f5452d8d9b0a7636646d18d5f18f236946a08f431e963d8429983c9049e0894350800480830d7c1a8805d008200bc11a8287025a0c747938069025a0c7479383b301e2395202ec041005e08d4143807b068a0c14096805d00be01a60788e7080bf017c10d405d825a085402e8f2706a501761a4801f05d201a413f82f704c20c6c135825b00ba197c23481331f8a2b840828085018e0a440bc406984ba097c0cf865721ce116202fcf2706550176130831b069a096a020c35119c60b3400f802f04020aac11a805d04863fb420a8041006606846bb8e9f00de3d2c70582a31d710106166804080bb0174130801f005e0ccc03d82e900be123c1af831b068a0c1412d827f069206dc165834d02660454082818d1456026c0bc405f80ba0b341af801f05ee092a02ec12d005f00bc671802f00d2017c155829f1a2237541078ca300f20194235805d1eb901a6017805f046a0a1c8738781191a0d44163402f80be007c0178e5b059a00cc74a402f80be007c01782ab00d20104661859900e901a602f8069005e007c03b8e711d06020c0194077803e0b3401d91491fda3bcc21584fb00ee06848a9846f02d901de0198eb880d3017c11a888f0f32033a02fc0771b4201a403b819700be00bc155803b22923fb42158c8122a6373c2378dc280ef338c02f8069055631e403c8a5b00de0a7c6bc406980d233ca02fc05f19e6017c034cce319cd017e01782ab046a098c143805f00ee0d5404a8069015202f46404095a26a02f46a6406980d20bcc35980d1012a032c05e846f040e351205ec03b1f824a248ab8f82812b223c05e82bd05a20b8a03bc287055600bc02f8a5b18f234247a686bb0d2e))) (q (q (ReplayFast.packedGroup 6 0x224234864e8113058417d8099014a2a1437a8749013e02b40e58089037902b604c81b9096a05cc08681d3037a009424a85430dc2022a052c16105f60dd40d88099003e150c05280ef037212d40b9810d03a6009424a85f118f6022a052c099003e150c0b082fb09423e8c2f8809f88c6027a051c46b1471027e0b4808503a50276233864e8133032423580a48117288c235890080ab01548d191ca80ab022c02a8201002e000c2a180010131015604f8055019102660e080551225022e51c846b00150076489801d11a1020649d88e312d611cc49540738182032c0518df1018901ae03c811080cf1414079850501ae0bd403380bb021638dc67f80b3028611ac22f809880cf43f403380790236004a033c50501e5016e05f802880b3016402d802880cb417402c8080805300040c0807324fe00040c0800b019e150c330806b00ce039401481391f9216ac0c887710e9e15cc2ab806502c901ce00580cf0a8601ac03380e5005204e408f833b01123f2406d8065032101ae03380e5005204e424c807280cf033c000818100d6059401481390116047c19d80668117033c1a892c702aa4b040b581b502a2056a033c0670af101ae035807380020602035c06b005204e400584a1019e150c3308a25043e01cc04284a904ca3c9c0418e8a80e700a409c83390942033c81587730e1a19842a18a25043e094478683d280d747540ed40658ad602d40678661005204e47938fcb043e28940ed402982aa0d742328251021a0c34011c17b037212d41a590bb20fe0ea4041401d9fd6002a008c22d00510006008800102060d8c9304001800204747b5801d06be0aba00ed20f0046040c3368f6b06be0ae43188065003a49848dd82631f4901967b58103002212ac1af919d07ca0ae452c866d0c6217e40719261050e3dfa011c0110956040c66c8a5906be0ae2000c347020617241cf80230b920044312811900ca0d64081866d1ed6020c10281d7048e01cc22e85e505e201ac8d582870aca0874000406b9ed6040c0088073091e03840ce85d905820c3c07c806b04f219a448b81cf03bd008e2e4801102320d64081808303ae091c22e808b0bca04143af401186be18dc08e835f204619b431a86370046040c7b5801124320b9411f40118cda0d7c1c590230c6a0cc431b802302063dac0568127173e40440088ff90c7e0272056c66d06be18d42fd90230046062a04ec0730641008e090835f020604643368f6b0c6e18d42fd85c90046048c0928263015a0acc7d281f501390496093812386be18dc2e4866d0c6a40941da81211ed6090411485f904c60b941598fa514e2412a090c35f0c6e017412041038b9612cc0c440018206000208ec05d24c104661af8f6b055e00aa08ac8d512421e0a089c5eb1b4902f679380828003000405e4111800208ca006c0010019043e000825a821700041a9410780021952053c001014d0416000862e8133000404c410380020ca207fc001051103de000831481e7000493b40f180023ca2077c00104c103b6000848081d7000418d401d80020072070c0011049037e000827681bb00047cf40db800209fa06bc00123e9033e0008244819700040fd40c98002243a062c00102f10306000813e814b000452440a3800204c204fc0010245020e00080f080cb18b425591a680a7000c02980bb00ca01fe5ab805e80cb02ec08840538176014c01d859700bd014e0298c1300320f2460685991815017e02b803b07423b64063800509be13840d284b51162446c0dc8f1908860cfc0c7917f0c9a04f41d4829880af417c785812480a7000c1e78dc6806706e482b4013800214a2001cdcd0176368a000c0330192014c0098241000600048098dad002609040008517053e0482029c0cf006700cc02f80130002014c087882720f601946d94053800601e4009823b043e0904019805f000215bc4bf8bf91e7a005c0fe817d0486089c1ae80db0d6e0aa4368805704f900ce019801304820ccc11d821f09ae007c00182e90002496c9308345029a058c1be86f30dce3ff402c80eb1eaa03b2019c0132115000e00183ed0066014c949835b050900ce02f80330006004c8d5810f014900ce001805f002600042b7807f021e00cc0258dcd042602fc110407f8026000403f80c512fd0206101805b023d017e64689530027027c02f8083010216042bf801300f203041f6800504723d6415c80a3050e439c000830b20c61172051c0010bb60c2c16a858e813f031c009405f8026020c03c808119c616042bf800100be00141f68f591e324a2c06382630616418c209405f80260014041801300f20b840008239222e031c02f40838b0a004c04180051eb1020e00980050106030472d8e3d07da0004185809f0ce20a84146879b03724b34197903104f60a0a04fcecf1da5020e00080a300260c2c01d8597000a020c06182b9051a3b6426f809f011e455c88c40a38106004c0029018813f471c09d80c301820004185828f023a028c7c340838106004e000801301ae032c04f80f28197032c0098d828197032c06bc013019e3682032cafd002d004e000801319c63c2c671803b000201942cb905e8027005c00980cf8002040c00b40cb80020312063c0c300720aac1b0400180021624096821b252636b2062c013002d02f62948d86816f1074062405386b6) (ReplayFast.packedGroup 6 0xa4222800d21c1001e00f8e050065000e001800700b500060008d228077090c50b403980020332010c24302150076010801c806f000468c40358002167a019c00117f100c6058801c805f416400e402d91220072014c24301b5009e0008d10804b0004679401b84ae007200cc00119cd005e0008cf0802700046724011800233da007c56b003900360f3801c801700042cf82b705020202003c0012301000e6008001800e0004001800b00ce00fa005c003000e00940018007001a0ad4005801f041e0d7c1a880a703de150c169400b80ae000e001820f0021000e00184ff001a09540058241057201e46bf8c81006e036478186bb0d2e36840d2807f029e0284080400b84aa000c27f801105d2001c1998005055a0d741a8803104760194781821f00161acc35c86f301a21cfc373801300ce003a009c00d226a35fc6d0859500a605346409171084e2382008c0070001003e006803d18f235e46048f431f51002602c8000800f003c024801b001e003415a8007046a018c10b4007801e004400b82011872004c0188f3d03aa1aec70e86b90dca1cfc34286b301a2003415a83330036377c00c8e870b2a01442f590cd025e0f8c00181dd1cf2108c07e839d00c20024003804506f20dec01680431bcd006e007821d00ce005c72e40199c3a377c6aa8e87057e013a00bc00f002e006400d8217007201da00dc24100330044007800d003208d410b80631caa02f4008800f0032085c006823500c639546cb801700720d7404b808300f61e4a00cc34506ba0d4400b82b10022003c10b80150476006c0f381e904b2095c01081170602039c0d78019004e007c18782de804f366c26280b68033003c10e8351056202e400c8791033a023200dc00d2206308c1754019802a003c10b835f068a0d4415883330062080473286b90e7e13fc006801904b2045c0738791187630841ef8c188033087c881801d0062080473286b70e8613fc0078c3b1842302461785eb025e03ac0878f05073a183c0484017801e003415b800f0091004e007821c8023003c033821c801f00440078305061208040068ddf0062074435d86970026031c0028caf1c7e0ae403c805d04360cac09580fb029e0a5a009c0110006003c12a80e8802300440638fcd00230044006801300f2001415c401380260044100800f0082399435d869709fe0c24006812b1bba036407d88e921ae053c74282ad006a1054232845d005e3862009c00f001a004c15c80791959004e002801184820ab4100800f0082399435d8697001a00440958029002602fc6bc8a5b00dd004e61d91931831004600780e918f1003e00780c71f9a003e006800f000a0cf2007c2010062074435d869700ce00340078241055a382c66791931d71003e120806704020ab4008800d190235fc0078dce8023007c033830905d2012c05f925b24c208ec1a2806d043e150c039400f884e01ba006c00d00ce003c008800f001a019c1518001101e083c02f40119e160002007c00d00263fb400680670436087416880110026003c15182a10886438401981a4801f08e467e803b055e01340b8800f20362592009c241002300340338610801f0a4c008400d801a003c1008012801b003400780170402223c79a8e5a802f0804785820b0a26015467e824101e20b9415d400f80020064151800f002e085418282a11122438422290e1001e4164076829d010e117200cc017001e003410b81eb0032168c2818ee103b1006600682bb001a003c10b81e9008d005e000800f1122087415082a3001e009c8708cd918863d3435c873f0a12086c006823900d2163471e8e850ef63a0a007c00f002e004c6d0400f801e0c2415082a305d200740858a5b0032041c50d8557064a105a00cc00f05460a84224844500fa0b84182800d0032365c31180dd089a130c254858f0471003e007800d003601560128001057604d4105401b801e051c10e800d0576140c10b8513001e0bbc02a801b151608e202ac2dd05b609d418f808f0461003e007800d0136011a007c00f001a009415d400f8092087410b851300aa07fc007800d0129015600682bb042e07b4023401b83fe02a400d9238801b0a94153800c804b000478587bd01e100360068005007e01040e886b90dca00947a3800d046a0d4406d87811e4e020c72a400d853e003201fc20f01a900360068f3d007e01040ea80010d72085c3728025003e0b7c7a38029017e4444845823b17d6109c06d807501a643fa012c001042e3d946c18c790226369439c82ff1b2e367415e822e801b08040098f0a80170df4898800c8003059c0058f590002037c07f800280170004199802500ca037c01481b311fa029c07f800b02920782012c00111fa00a405383570686233c47581bf0015007602a801d120600742358a2c803b021404c83750002024c044802901b6244c0d9801d11a206e425a810d02e60094005890d011624a42a18495066e3fda00ec08500520264000814f0039024e0428910811311943274085810a00042358a4c810b026404480851fd6028a042c085013a02640448279036211ac4c284b5021a0d7451c80330a86364c0454085810a11ac0494085813202247f58a35013a021404480991fd60dca049c099011209e40d88375130a291c1ae92cd1f42030c51c80930a8606ec543408982c2)) (q (ReplayFast.packedGroup 3 0xa003c005000600440038017084614747da8051002a0a94155834506a23bfc031801300e245ac084819c800f0044001800502ee123c7da80f5054a0aac1a283511dfe018c009821f0bd602bc0ef81151fce1762002c9910007000c03580030016085400380ed00ce046c1828019004e001415c8021005a00bc01890e1010e0a72005c2bb0006085c08280ab02360d741a2800a800f000c035800304760904033908b06ba0d141af800b042a001c00c400b8006019c10b800d002600442f5800a8007086c0009293043a00ec007801d060a45647da8037000608d47f6802306a9000e0018024801b0adc01a803901ee) (ReplayFast.packedGroup 2 0x480011ed6000c00a926106be0d82000c00500ce00040018015004e090467e81c906c10016001825504390006002800100ce009a002c0050016001c28e8fb500a2000c00a82a505560d140318eff00e208d4952916b003606bc10e8067005613140ee400b8562))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25854 : (runProg 6 (evenMask 217) (s25854,get4 s25854 0) p25854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u34 := (R u44 (R u36 (R u4 Z1833 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z5291,Z970,Z970⟩,⟨Z2109,(R (R Z6914 u52 52) u82 82),Z2109,Z2109⟩,⟨(R u127 Z3162 127),Z7619,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z262,Z4806,Z262,Z262⟩,⟨Z1235,(R Z5679 u102 102),Z1235,Z1235⟩,⟨Z2329,(R (R Z7092 u52 52) u88 88),Z2329,Z2329⟩,⟨Z3357,(R Z7765 u34 34),Z3357,Z3357⟩⟩,⟨⟨(R Z484 u26 26),(R Z4954 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1420 u26 26),(R Z6067 u35 35),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2550 49),(R Z7226 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3661⟩,⟨⟨Z721,Z5095,Z721,Z721⟩,⟨Z1629,(R Z6483 u52 52),Z1629,Z1629⟩,⟨Z2902,(R Z7500 u88 88),Z2902,Z2902⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4644 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1045 u22 22),Z5451,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2146,(R Z6972 u34 34),Z2146,Z2146⟩,⟨Z3200,(R Z7656 u35 35),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z318 15),Z4853,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1317 90),Z5738,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2368,(R Z7125 u52 52),Z2368,Z2368⟩,⟨Z3455,(R Z7816 u52 52),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z555 79),(R Z4990 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R Z6131 u34 34),Z1482,Z1482⟩,⟨Z2686,(R (R Z7261 u35 35) u82 82),Z2686,Z2686⟩,Z3706⟩,⟨⟨(R u79 Z752 79),(R Z5158 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6559 u34 34) u52 52),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),(R (R (R Z7528 u34 34) u52 52) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4740 u76 76),Z88,Z88⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5493,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2184 u108 108),(R (R Z7006 u35 35) u52 52),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7696 u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u4 Z370 4),Z4891,(R u4 Z370 4),(R u4 Z370 4)⟩,⟨Z1344,(R Z5802 u102 102),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7154 u40 40),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3500⟩,⟨⟨(R u79 Z648 79),(R (R Z5022 u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6203 u82 82),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2764,(R (R Z7310 u34 34) u88 88),Z2764,Z2764⟩,Z3810⟩,⟨⟨Z811,Z5211,Z811,Z811⟩,⟨(R Z1918 u102 102),Z6627,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2997,(R (R Z7551 u40 40) u88 88),Z2997,Z2997⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4771,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R Z5619 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z7043 u34 34) u82 82),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3266 63),(R (R Z7741 u34 34) u40 40),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4918 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z5850 u124 124),Z1389,Z1389⟩,⟨(R u113 Z2527 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3578⟩,⟨⟨Z693,(R Z5044 u76 76),Z693,Z693⟩,⟨(R u86 Z1546 86),Z6327,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 Z2841 127),(R Z7403 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3860⟩,⟨⟨Z937,(R Z5259 u102 102),Z937,Z937⟩,⟨Z2007,(R Z6707 u52 52),Z2007,Z2007⟩,⟨(R u127 Z3061 127),(R Z7596 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4520 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),Z5297,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2121,(R (R Z6949 u34 34) u88 88),Z2121,Z2121⟩,⟨(R u127 Z3166 127),Z7629,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4811 u124 124),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1259 u26 26),(R Z5717 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2344 u111 111),(R Z7098 u35 35),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3392,(R (R Z7773 u35 35) u52 52),Z3392,Z3392⟩⟩,⟨⟨(R u90 Z495 90),(R Z4959 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1431 90),Z6087,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7235 u52 52) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3671⟩,⟨⟨(R u15 Z728 15),(R Z5118 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1654 u88 88),Z6519,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2910 u88 88),(R (R Z7510 u88 88) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4676,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1052 86),Z5458,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2155,(R Z6980 u118 118),Z2155,Z2155⟩,⟨Z3215,(R Z7665 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z334 79),Z4858,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1324 90),(R Z5745 u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u112 Z2375 112),(R Z7131 u34 34),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3462,(R (R Z7831 u40 40) u52 52),Z3462,Z3462⟩⟩,⟨⟨(R u4 Z579 4),(R Z4997 u76 76),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1494,Z6147,Z1494,Z1494⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R (R Z7275 u40 40) u52 52) u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3739⟩,⟨⟨(R u15 Z759 15),(R Z5164 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z6567 u34 34),Z1809,Z1809⟩,⟨(R u113 Z2955 113),(R (R Z7533 u35 35) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4087 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4745 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,(R Z5506 u124 124),Z1133,Z1133⟩,⟨(R Z2188 u108 108),(R (R Z7019 u40 40) u52 52),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7704 u35 35),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4901 u124 124),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1362,(R Z5808 u102 102),Z1362,Z1362⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z7160 u52 52),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,Z3525⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),(R (R Z6222 u52 52) u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2777 u22 22),(R (R Z7317 u52 52) u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5219,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,(R (R Z6647 u40 40) u118 118),Z1932,Z1932⟩,⟨(R u90 Z3009 90),(R (R Z7562 u88 88) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4776,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1188,(R Z5624 u102 102),Z1188,Z1188⟩,⟨(R u44 Z2258 44),(R Z7052 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3273 63),(R (R Z7746 u34 34) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4924 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5855 u124 124),Z1394,Z1394⟩,⟨(R u113 Z2531 113),(R (R (R Z7206 u35 35) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3591⟩,⟨⟨Z704,(R Z5055 u76 76),Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6362 u34 34) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2850 127),(R (R Z7450 u34 34) u52 52),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3868⟩,⟨⟨Z949,Z5263,Z949,Z949⟩,⟨(R Z2027 u111 111),Z6889,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u44 Z3083 44),(R (R Z7602 u35 35) u52 52),(R u44 Z3083 44),(R u44 Z3083 44)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4536,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5310 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2134,(R Z6953 u88 88),Z2134,Z2134⟩,⟨Z3186,(R Z7633 u34 34),Z3186,Z3186⟩⟩,⟨⟨(R u86 Z285 86),(R Z4836 u124 124),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1265 90),(R Z5722 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2353,(R Z7108 u34 34),Z2353,Z2353⟩,⟨Z3399,(R (R Z7791 u35 35) u52 52),Z3399,Z3399⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4964 u76 76) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1464,(R Z6102 u82 82),Z1464,Z1464⟩,⟨(R u113 Z2623 113),(R (R (R Z7248 u34 34) u35 35) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3682⟩,⟨⟨(R u79 Z742 79),(R Z5136 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z6539 u34 34),Z1659,Z1659⟩,⟨(R u49 Z2917 49),(R (R Z7519 u52 52) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z4040⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4704 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1059 86),(R Z5473 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2170,(R (R Z6994 u34 34) u40 40),Z2170,Z2170⟩,⟨(R Z3225 u118 118),(R Z7683 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4873 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1333 90),(R Z5752 u124 124),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2381,(R Z7136 u34 34),Z2381,Z2381⟩,⟨Z3467,(R Z7841 u52 52),Z3467,Z3467⟩⟩,⟨⟨Z618,(R Z5004 u76 76),Z618,Z618⟩,⟨Z1499,(R Z6162 u118 118),Z1499,Z1499⟩,⟨(R u49 Z2707 49),(R (R Z7281 u82 82) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3746⟩,⟨⟨(R u15 Z764 15),Z5178,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),(R (R Z6595 u35 35) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2965,(R (R Z7538 u35 35) u88 88),Z2965,Z2965⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4750 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R Z5589 u102 102),Z1142,Z1142⟩,⟨Z2235,(R Z7032 u118 118),Z2235,Z2235⟩,⟨(R u127 Z3253 127),(R (R Z7730 u52 52) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4906 u76 76),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1369,Z5818,Z1369,Z1369⟩,⟨(R u49 Z2509 49),(R Z7171 u52 52),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3547⟩,⟨⟨Z677,(R Z5031 u76 76),Z677,Z677⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6242,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 Z2808 63),(R (R Z7355 u34 34) u40 40),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3830⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5240,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z6663 u52 52),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨Z3018,(R (R Z7566 u88 88) u118 118),Z3018,Z3018⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4781,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,(R Z5654 u102 102),Z1192,Z1192⟩,⟨Z2303,(R Z7068 u88 88),Z2303,Z2303⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R (R Z7751 u34 34) u40 40) u52 52),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4929 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,(R Z5868 u124 124),Z1402,Z1402⟩,⟨(R u113 Z2535 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨Z712,Z5062,Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6378 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2863,(R Z7465 u52 52),Z2863,Z2863⟩,Z3877⟩,⟨⟨Z953,(R Z5277 u102 102),Z953,Z953⟩,⟨(R u112 Z2076 112),(R Z6899 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u63 Z3127 63),Z7608,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4548 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5440,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u44 Z2139 44),(R Z6961 u34 34),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3195,(R Z7648 u34 34),Z3195,Z3195⟩⟩,⟨⟨Z300,(R Z4847 u124 124),Z300,Z300⟩,⟨Z1277,(R Z5730 u124 124),Z1277,Z1277⟩,⟨Z2358,Z7114,Z2358,Z2358⟩,⟨Z3420,(R Z7799 u40 40),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4982 u76 76) u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1470,(R Z6115 u88 88),Z1470,Z1470⟩,⟨(R u113 Z2634 113),(R (R (R Z7254 u34 34) u52 52) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3697⟩,⟨⟨(R u79 Z747 79),Z5145,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6554 u34 34),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2930 49),(R (R Z7523 u34 34) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4734 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5479 u102 102) u124 124),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2180,(R (R Z6999 u34 34) u118 118),Z2180,Z2180⟩,⟨(R Z3229 u118 118),(R (R Z7690 u34 34) u40 40),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z353,Z4886,Z353,Z353⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5796 u102 102),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2393,(R Z7145 u40 40),Z2393,Z2393⟩,⟨Z3493,(R (R Z7852 u52 52) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z643,(R Z5009 u76 76),Z643,Z643⟩,⟨Z1510,(R (R Z6178 u82 82) u88 88),Z1510,Z1510⟩,⟨(R u113 Z2743 113),(R (R (R Z7290 u52 52) u82 82) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5185 u124 124),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1893,Z6615,Z1893,Z1893⟩,⟨(R Z2988 u26 26),(R (R Z7544 u88 88) u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),(R Z4759 u102 102),(R u36 (R u4 Z160 4) 36),(R u36 (R u4 Z160 4) 36)⟩,⟨Z1168,Z5605,Z1168,Z1168⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7036 u118 118),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3259 127),(R (R Z7737 u34 34) u35 35),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4912 u76 76) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R Z5826 u124 124),Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R (R Z7178 u34 34) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3560⟩,⟨⟨Z688,(R Z5039 u76 76),Z688,Z688⟩,⟨(R u86 Z1541 86),(R Z6282 u52 52),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 Z2826 63),(R (R Z7363 u35 35) u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3847⟩,⟨⟨Z917,Z5251,Z917,Z917⟩,⟨(R Z2001 u40 40),(R Z6690 u52 52),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3036 63),(R (R Z7590 u34 34) u40 40),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4801,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1202,(R Z5673 u102 102),Z1202,Z1202⟩,⟨Z2319,(R (R Z7085 u34 34) u88 88),Z2319,Z2319⟩,⟨Z3324,(R (R Z7757 u34 34) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z472,(R Z4934 u76 76),Z472,Z472⟩,⟨Z1412,Z6031,Z1412,Z1412⟩,⟨(R u113 Z2540 113),(R (R Z7218 u35 35) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3617⟩,⟨⟨Z717,Z5070,Z717,Z717⟩,⟨Z1623,(R Z6410 u34 34),Z1623,Z1623⟩,⟨(R Z2883 u40 40),(R (R Z7491 u34 34) u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3881⟩,⟨⟨Z965,(R Z5282 u102 102),Z965,Z965⟩,⟨Z2104,(R (R Z6907 u34 34) u82 82),Z2104,Z2104⟩,⟨(R u127 Z3151 127),(R Z7612 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4492,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,Z5293,Z971,Z971⟩,⟨Z2110,(R (R Z6915 u82 82) u118 118),Z2110,Z2110⟩,⟨(R u127 Z3163 127),(R Z7620 u52 52),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4807,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1247,(R Z5691 u124 124),Z1247,Z1247⟩,⟨Z2330,(R (R Z7093 u88 88) u118 118),Z2330,Z2330⟩,⟨Z3375,(R (R (R Z7766 u34 34) u52 52) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R Z485 u26 26),(R Z4955 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1421 90),Z6071,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2569 113),(R (R Z7228 u34 34) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3665⟩,⟨⟨Z722,Z5099,Z722,Z722⟩,⟨Z1630,(R Z6494 u34 34),Z1630,Z1630⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7502 u34 34) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4652,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u22 22),(R Z5452 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2148 44),Z6974,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3201,(R (R Z7657 u35 35) u52 52),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z320 15),Z4854,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1318 90),Z5740,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2369 u48 48),(R (R Z7128 u34 34) u35 35),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3456,(R (R Z7820 u40 40) u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z556 79),(R Z4991 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z6135 u35 35),Z1490,Z1490⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R (R Z7262 u35 35) u52 52) u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3733⟩,⟨⟨(R u79 Z754 79),(R Z5159 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6562 u34 34) u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2947 113),(R (R (R Z7529 u34 34) u88 88) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4742 u76 76) u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,Z5496,Z1129,Z1129⟩,⟨(R Z2185 u108 108),(R Z7009 u40 40),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3238 63),(R Z7697 u35 35),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4892 u124 124),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1345,(R Z5804 u102 102),Z1345,Z1345⟩,⟨(R u112 Z2494 112),(R (R Z7155 u40 40) u52 52),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3517⟩,⟨⟨(R u79 Z656 79),(R (R Z5023 u76 76) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1528 86),(R (R Z6207 u40 40) u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2767,(R (R Z7313 u40 40) u88 88),Z2767,Z2767⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5213 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6631 u40 40),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u90 Z2998 90),(R (R Z7554 u52 52) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4772,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R Z5620 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2252 44),(R (R Z7046 u40 40) u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3268 63),(R Z7742 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4919 u76 76) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,Z5851,Z1390,Z1390⟩,⟨(R u113 Z2528 113),(R Z7194 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3582⟩,⟨⟨Z694,(R (R Z5045 u76 76) u124 124),Z694,Z694⟩,⟨Z1553,(R Z6350 u88 88),Z1553,Z1553⟩,⟨(R u127 Z2846 127),(R Z7407 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩,⟨⟨Z938,Z5260,Z938,Z938⟩,⟨Z2009,(R Z6711 u118 118),Z2009,Z2009⟩,⟨(R u127 Z3062 127),(R (R Z7598 u35 35) u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4524,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z5301 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2122,(R (R Z6950 u35 35) u88 88),Z2122,Z2122⟩,⟨Z3175,(R (R Z7630 u52 52) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z273 u22 22),Z4812,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1260 u26 26),(R Z5718 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2345 u111 111),Z7099,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3393,(R (R Z7778 u35 35) u40 40),Z3393,Z3393⟩⟩,⟨⟨(R u90 Z502 90),(R Z4960 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z6091 u52 52),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2594,(R (R Z7236 u82 82) u118 118),Z2594,Z2594⟩,Z3672⟩,⟨⟨(R u15 Z732 15),(R Z5125 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1655,(R (R Z6534 u34 34) u35 35),Z1655,Z1655⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7512 u34 34) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3992⟩⟩,⟨⟨⟨Z35,Z4684,Z35,Z35⟩,⟨(R u86 Z1053 86),Z5461,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2167,(R Z6990 u118 118),Z2167,Z2167⟩,⟨Z3216,(R (R Z7670 u40 40) u52 52),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z335 79),(R Z4868 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1326 90),Z5746,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 Z2377 112),(R Z7133 u34 34),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3463,(R (R Z7832 u40 40) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u44 (R u4 Z580 4) 44),(R (R Z5000 u76 76) u124 124),(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,⟨Z1495,Z6155,Z1495,Z1495⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R Z7276 u40 40) u82 82) u118 118),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3741⟩,⟨⟨(R u15 Z760 15),Z5175,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R Z6587 u35 35),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2956 113),(R (R Z7535 u35 35) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4746 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,Z5507,Z1135,Z1135⟩,⟨Z2189,(R Z7021 u40 40),Z2189,Z2189⟩,⟨(R u127 Z3249 127),(R Z7709 u52 52),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4902,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1363,(R (R Z5814 u102 102) u124 124),Z1363,Z1363⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z7167 u52 52),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3536⟩,⟨⟨(R u79 Z660 79),(R (R Z5028 u76 76) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),(R (R Z6223 u52 52) u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2778 u22 22),(R (R Z7318 u88 88) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5220 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R Z6651 u40 40),Z1933,Z1933⟩,⟨(R u90 Z3010 90),(R Z7563 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4777,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1189,(R Z5636 u124 124),Z1189,Z1189⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7054 u88 88),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3292 127),(R Z7747 u34 34),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4925 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,Z5856,Z1399,Z1399⟩,⟨(R u113 Z2532 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3595⟩,⟨⟨Z706,(R (R Z5056 u76 76) u124 124),Z706,Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6363 u34 34) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2852 127),(R (R Z7451 u34 34) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3873⟩,⟨⟨Z950,Z5265,Z950,Z950⟩,⟨(R Z2029 u111 111),(R Z6891 u34 34),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u44 Z3087 44),(R Z7604 u35 35),(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z5311,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2135,(R Z6955 u88 88),Z2135,Z2135⟩,⟨Z3188,(R (R Z7643 u34 34) u35 35),Z3188,Z3188⟩⟩,⟨⟨(R u86 Z287 86),Z4838,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1267 90),(R (R Z5723 u102 102) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2355,(R Z7109 u35 35),Z2355,Z2355⟩,⟨Z3412,(R (R Z7792 u35 35) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z512,(R Z4965 u76 76),Z512,Z512⟩,⟨Z1465,(R Z6103 u82 82),Z1465,Z1465⟩,⟨(R u113 Z2624 113),(R (R Z7249 u34 34) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3684⟩,⟨⟨(R u79 Z743 79),(R Z5139 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6543 u34 34) u40 40),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2920 49),(R (R Z7520 u88 88) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4724 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,(R Z5475 u102 102),Z1075,Z1075⟩,⟨Z2171,(R Z6995 u34 34),Z2171,Z2171⟩,⟨Z3226,(R (R Z7685 u52 52) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4874 u102 102) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5789 u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u112 Z2386 112),(R (R Z7142 u35 35) u52 52),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3488,(R (R Z7849 u52 52) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z621 15),(R Z5005 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R Z6163 u118 118),Z1500,Z1500⟩,⟨(R u49 Z2719 49),(R (R Z7287 u52 52) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3747⟩,⟨⟨(R u15 Z766 15),Z5180,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R Z6599 u35 35),Z1817,Z1817⟩,⟨Z2966,(R (R Z7539 u40 40) u88 88),Z2966,Z2966⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4751,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1153,(R Z5596 u124 124),Z1153,Z1153⟩,⟨(R (R Z2236 u108 108) u111 111),Z7033,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3254 127),(R (R Z7733 u34 34) u35 35),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z406,(R Z4908 u76 76),Z406,Z406⟩,⟨Z1370,(R Z5821 u124 124),Z1370,Z1370⟩,⟨(R u49 Z2510 49),(R Z7172 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3553⟩,⟨⟨Z678,(R (R Z5034 u76 76) u124 124),Z678,Z678⟩,⟨(R u90 Z1538 90),(R Z6254 u34 34),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 Z2811 63),(R (R Z7359 u34 34) u52 52),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3831⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5245 u124 124),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z6667 u118 118),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u63 Z3019 63),(R Z7578 u34 34),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4782 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1199,Z5656,Z1199,Z1199⟩,⟨Z2316,Z7070,Z2316,Z2316⟩,⟨(R u127 Z3299 127),(R (R (R Z7752 u34 34) u40 40) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z455,(R Z4930 u76 76),Z455,Z455⟩,⟨Z1403,(R Z5872 u124 124),Z1403,Z1403⟩,⟨(R u113 Z2536 113),(R (R (R Z7212 u52 52) u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩,⟨⟨Z714,(R Z5064 u102 102),Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6390 u52 52) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z7476 u52 52),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3878⟩,⟨⟨Z960,(R Z5278 u102 102),Z960,Z960⟩,⟨(R (R Z2079 u100 100) u102 102),Z6900,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3128 63),(R Z7609 u52 52),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4552,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5441 u124 124),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u44 Z2140 44),(R Z6968 u52 52),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3196,(R (R Z7649 u34 34) u52 52),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z308 15),(R Z4850 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z5735,Z1280,Z1280⟩,⟨Z2365,(R Z7115 u52 52),Z2365,Z2365⟩,⟨Z3446,(R Z7805 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z531 15),(R Z4984 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z6119,Z1471,Z1471⟩,⟨(R u113 Z2635 113),(R (R (R Z7255 u34 34) u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3701⟩,⟨⟨(R u79 Z748 79),(R Z5146 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6555 u34 34),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2932 49),(R (R (R Z7524 u34 34) u40 40) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4736 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5486 u124 124),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2181,(R Z7000 u34 34),Z2181,Z2181⟩,⟨(R u63 Z3233 63),(R Z7693 u34 34),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u4 Z354 4),(R Z4887 u124 124),(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5799 u102 102),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R Z2399 u102 102),Z7148,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3495⟩,⟨⟨(R u79 Z645 79),(R (R Z5010 u76 76) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z6194 u34 34) u82 82),Z1516,Z1516⟩,⟨(R u113 Z2744 113),(R (R Z7291 u52 52) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩,⟨⟨(R u79 Z792 79),(R Z5190 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1894,(R Z6617 u52 52),Z1894,Z1894⟩,⟨(R Z2989 u26 26),(R Z7545 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z4765,(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨Z1174,(R Z5606 u124 124),Z1174,Z1174⟩,⟨(R Z2241 u111 111),(R Z7037 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3261 127),(R (R (R Z7738 u34 34) u35 35) u52 52),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4914 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z5835 u124 124),Z1381,Z1381⟩,⟨(R u49 Z2524 49),(R (R Z7181 u40 40) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3561⟩,⟨⟨Z689,(R (R Z5040 u76 76) u124 124),Z689,Z689⟩,⟨Z1542,Z6290,Z1542,Z1542⟩,⟨(R u127 Z2834 127),(R Z7385 u52 52),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3848⟩,⟨⟨Z922,Z5255,Z922,Z922⟩,⟨(R (R Z2002 u35 35) u40 40),(R Z6691 u52 52),(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,⟨(R u63 Z3037 63),(R Z7591 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4318⟩⟩,⟨⟨⟨Z247,Z4802,Z247,Z247⟩,⟨(R Z1204 u22 22),(R Z5674 u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2326,(R Z7087 u88 88),Z2326,Z2326⟩,⟨Z3325,(R Z7758 u34 34),Z3325,Z3325⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4935 u76 76) u124 124),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1413,(R Z6035 u82 82),Z1413,Z1413⟩,⟨Z2541,(R Z7219 u82 82),Z2541,Z2541⟩,Z3618⟩,⟨⟨Z718,(R Z5071 u124 124),Z718,Z718⟩,⟨Z1624,(R Z6411 u34 34),Z1624,Z1624⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z7494 u40 40) u88 88),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3882⟩,⟨⟨Z966,(R (R Z5283 u102 102) u124 124),Z966,Z966⟩,⟨Z2105,(R Z6909 u82 82),Z2105,Z2105⟩,⟨(R u127 Z3152 127),(R Z7614 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4508 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,Z5295,Z972,Z972⟩,⟨Z2112,(R Z6916 u82 82),Z2112,Z2112⟩,⟨(R u127 Z3164 127),Z7622,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4808,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1248,Z5692,Z1248,Z1248⟩,⟨(R Z2342 u111 111),(R Z7094 u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3378,(R (R Z7767 u34 34) u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4957 u76 76) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1422 90),(R Z6075 u40 40),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2570 113),(R (R Z7231 u40 40) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3666⟩,⟨⟨Z723,(R Z5100 u124 124),Z723,Z723⟩,⟨Z1631,(R Z6495 u34 34),Z1631,Z1631⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7505 u40 40) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4668 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1048 u22 22),(R Z5455 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2149 44),(R Z6975 u40 40),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3209,(R Z7659 u35 35),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z328 79),Z4856,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1320 90),(R Z5741 u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2370 u48 48),(R Z7129 u34 34),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3458,(R (R Z7827 u40 40) u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4993 u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z6138,Z1491,Z1491⟩,⟨(R Z2695 u124 124),(R (R Z7269 u52 52) u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3735⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5162 u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1763 u102 102),(R (R Z6563 u34 34) u118 118),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z7530 u34 34) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4085 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4743 u76 76),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R Z5497 u124 124),Z1130,Z1130⟩,⟨(R Z2186 u108 108),(R Z7013 u52 52),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3241 63),(R Z7701 u35 35),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z383,Z4893,Z383,Z383⟩,⟨Z1355,(R (R Z5805 u102 102) u124 124),Z1355,Z1355⟩,⟨(R u112 Z2495 112),(R (R Z7156 u40 40) u118 118),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3521⟩,⟨⟨(R u79 Z657 79),(R (R Z5024 u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6211 u82 82),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2775 u22 22),(R Z7314 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3814⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5215,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6639 u40 40),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u90 Z3001 90),(R (R Z7555 u88 88) u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4773,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1181,(R Z5622 u102 102),Z1181,Z1181⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z7050 u52 52) u82 82),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3269 63),(R Z7744 u34 34),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4920 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R Z5852 u124 124),Z1392,Z1392⟩,⟨(R u113 Z2529 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3585⟩,⟨⟨Z695,(R (R Z5049 u76 76) u124 124),Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6354 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2847 127),(R (R Z7409 u88 88) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3864⟩,⟨⟨Z939,Z5261,Z939,Z939⟩,⟨(R Z2024 u111 111),(R Z6884 u82 82),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z3063 127),(R Z7599 u35 35),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z981,(R Z5305 u124 124),Z981,Z981⟩,⟨Z2131,(R Z6951 u88 88),Z2131,Z2131⟩,⟨Z3177,(R Z7631 u52 52),Z3177,Z3177⟩⟩,⟨⟨(R u86 Z276 86),Z4827,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1262 90),(R Z5719 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2347 u111 111),(R Z7100 u40 40),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3395,(R (R Z7781 u35 35) u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u90 Z504 90),(R Z4961 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1447,(R Z6095 u118 118),Z1447,Z1447⟩,⟨(R u113 Z2621 113),(R (R Z7238 u34 34) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3677⟩,⟨⟨(R u15 Z735 15),(R Z5129 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),(R (R Z6535 u34 34) u35 35),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2912,(R (R Z7515 u40 40) u88 88),Z2912,Z2912⟩,Z4000⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4688 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1057 86),(R Z5462 u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2168,(R (R Z6992 u34 34) u35 35),Z2168,Z2168⟩,⟨Z3222,(R Z7676 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z340 79),(R Z4870 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1327 90),(R Z5750 u124 124),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u112 Z2378 112),(R (R Z7134 u34 34) u52 52),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3464,(R Z7837 u52 52),Z3464,Z3464⟩⟩,⟨⟨(R u44 Z581 44),(R Z5001 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1496,(R Z6158 u52 52),Z1496,Z1496⟩,⟨Z2700,(R (R Z7277 u40 40) u82 82),Z2700,Z2700⟩,Z3742⟩,⟨⟨(R u15 Z761 15),(R Z5176 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R (R Z6590 u35 35) u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2958 113),(R (R (R Z7536 u35 35) u52 52) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4748 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1136,(R Z5508 u124 124),Z1136,Z1136⟩,⟨Z2229,(R Z7024 u52 52),Z2229,Z2229⟩,⟨(R u127 Z3250 127),(R (R Z7715 u40 40) u52 52),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4903 u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,(R Z5815 u102 102),Z1364,Z1364⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7168 u118 118),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3538⟩,⟨⟨Z669,(R Z5029 u76 76),Z669,Z669⟩,⟨(R u86 Z1535 86),(R Z6231 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2779 u22 22),(R Z7319 u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5221,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,Z6659,Z1934,Z1934⟩,⟨(R u90 Z3011 90),(R (R (R Z7564 u52 52) u88 88) u118 118),(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4778,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,(R Z5650 u124 124),Z1190,Z1190⟩,⟨Z2295,(R Z7058 u34 34),Z2295,Z2295⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7748 u34 34) u40 40),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4926 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R Z5862 u124 124),Z1400,Z1400⟩,⟨(R u113 Z2533 113),(R (R (R Z7208 u40 40) u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3598⟩,⟨⟨Z708,Z5058,Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6371 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2855,(R Z7452 u34 34),Z2855,Z2855⟩,Z3874⟩,⟨⟨Z951,(R Z5266 u124 124),Z951,Z951⟩,⟨(R u112 Z2064 112),Z6897,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3093 u52 52),(R Z7605 u40 40),(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4544,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R Z5312 u124 124),Z1005,Z1005⟩,⟨Z2136,(R (R Z6956 u52 52) u88 88),Z2136,Z2136⟩,⟨Z3192,(R Z7644 u34 34),Z3192,Z3192⟩⟩,⟨⟨(R u86 Z290 86),(R Z4840 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1268 90),(R Z5724 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2356,Z7110,Z2356,Z2356⟩,⟨Z3417,(R (R (R Z7794 u35 35) u52 52) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z518 15),(R Z4979 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1468,Z6106,Z1468,Z1468⟩,⟨(R u113 Z2632 113),(R (R (R Z7250 u34 34) u40 40) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3686⟩,⟨⟨(R u79 Z744 79),Z5141,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6546 u34 34),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2921 49),(R Z7521 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4732 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1110 86),(R Z5476 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2172,(R Z6997 u34 34),Z2172,Z2172⟩,⟨(R Z3227 u118 118),(R (R Z7688 u34 34) u35 35),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4875 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5793 u102 102),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u112 Z2387 112),(R (R Z7143 u35 35) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3489,(R Z7850 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z622 15),(R Z5006 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z6170 u82 82),Z1503,Z1503⟩,⟨(R u113 Z2738 113),(R (R Z7288 u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3749⟩,⟨⟨(R u79 Z786 79),(R Z5181 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1873,(R Z6603 u40 40),Z1873,Z1873⟩,⟨Z2977,(R Z7542 u88 88),Z2977,Z2977⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4753,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1154,(R Z5599 u102 102),Z1154,Z1154⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7034 u52 52) u118 118),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3256 127),(R (R (R Z7734 u34 34) u35 35) u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4909 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,Z5822,Z1371,Z1371⟩,⟨(R u49 Z2511 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3555⟩,⟨⟨Z683,(R Z5036 u76 76),Z683,Z683⟩,⟨(R u90 Z1539 90),(R Z6255 u34 34),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 Z2814 63),(R (R Z7360 u34 34) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3832⟩,⟨⟨(R Z887 u22 22),Z5247,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1977,Z6670,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R (R Z7588 u34 34) u35 35),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4783,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1200,Z5660,Z1200,Z1200⟩,⟨Z2317,(R Z7072 u34 34),Z2317,Z2317⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7753 u34 34) u40 40),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z459,(R Z4931 u76 76),Z459,Z459⟩,⟨Z1404,(R Z5915 u34 34),Z1404,Z1404⟩,⟨(R u113 Z2537 113),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3615⟩,⟨⟨Z715,Z5065,Z715,Z715⟩,⟨Z1606,(R Z6398 u88 88),Z1606,Z1606⟩,⟨(R Z2881 u52 52),(R Z7483 u52 52),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3879⟩,⟨⟨Z961,(R Z5279 u102 102),Z961,Z961⟩,⟨Z2083,(R (R Z6903 u82 82) u88 88),Z2083,Z2083⟩,⟨(R u63 Z3137 63),(R Z7610 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4600 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5443,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2142,(R Z6969 u118 118),Z2142,Z2142⟩,⟨Z3197,(R (R Z7650 u34 34) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z309 15),Z4851,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R Z5736 u124 124),Z1287,Z1287⟩,⟨Z2366,(R Z7116 u118 118),Z2366,Z2366⟩,⟨Z3451,(R Z7812 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z550 79),(R Z4988 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,Z6127,Z1478,Z1478⟩,⟨(R u113 Z2636 113),(R (R Z7256 u34 34) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3703⟩,⟨⟨(R u79 Z749 79),Z5147,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6557 u34 34) u52 52),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2940 113),(R (R Z7525 u34 34) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4738 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5491,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2182,(R Z7001 u35 35),Z2182,Z2182⟩,⟨(R u63 Z3234 63),(R (R Z7694 u34 34) u52 52),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u4 Z359 4),Z4888,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1341,(R (R Z5800 u102 102) u124 124),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7149 u52 52),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3496⟩,⟨⟨(R u79 Z646 79),(R Z5011 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z6195 u34 34) u82 82),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2745 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5192 u124 124),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1896,(R Z6619 u52 52),Z1896,Z1896⟩,⟨(R Z2990 u26 26),(R (R (R Z7549 u40 40) u52 52) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4114 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u4 Z162 4),(R Z4766 u124 124),(R u4 Z162 4),(R u4 Z162 4)⟩,⟨(R Z1176 u88 88),Z5607,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z7039 u82 82) u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R (R Z7739 u34 34) u35 35) u118 118),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4915 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1382,(R Z5837 u124 124),Z1382,Z1382⟩,⟨(R u113 Z2525 113),(R Z7184 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3572⟩,⟨⟨Z690,(R Z5041 u76 76),Z690,Z690⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6310 u34 34),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 Z2837 127),(R Z7392 u52 52),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3849⟩,⟨⟨Z934,(R Z5256 u124 124),Z934,Z934⟩,⟨Z2004,(R Z6695 u118 118),Z2004,Z2004⟩,⟨(R u127 Z3056 127),(R (R Z7594 u34 34) u52 52),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4322⟩⟩,⟨⟨⟨Z249,(R Z4804 u102 102),Z249,Z249⟩,⟨(R Z1205 u22 22),(R Z5677 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2327,(R (R Z7088 u40 40) u88 88),Z2327,Z2327⟩,⟨Z3327,(R (R Z7763 u34 34) u52 52),Z3327,Z3327⟩⟩,⟨⟨(R Z482 u26 26),(R Z4936 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1414,(R Z6062 u34 34),Z1414,Z1414⟩,⟨(R u49 Z2546 49),(R (R Z7220 u40 40) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3619⟩,⟨⟨Z719,Z5072,Z719,Z719⟩,⟨Z1627,(R Z6454 u34 34),Z1627,Z1627⟩,⟨(R (R Z2885 u40 40) u52 52),(R Z7497 u88 88),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,Z3884⟩,⟨⟨Z967,(R Z5284 u102 102),Z967,Z967⟩,⟨Z2107,(R (R Z6910 u40 40) u82 82),Z2107,Z2107⟩,⟨(R u127 Z3153 127),(R (R Z7615 u40 40) u52 52),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4464 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4512,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R Z5296 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2113,(R Z6947 u88 88),Z2113,Z2113⟩,⟨(R u127 Z3165 127),(R Z7627 u52 52),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4810,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1256 u26 26),(R Z5707 u124 124),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2343 u111 111),(R Z7097 u34 34),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3380,(R (R Z7768 u34 34) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z492,(R Z4958 u76 76),Z492,Z492⟩,⟨Z1425,Z6079,Z1425,Z1425⟩,⟨(R u113 Z2575 113),(R Z7234 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3670⟩,⟨⟨(R u15 Z726 15),Z5116,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1653 u88 88),Z6503,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7509 u52 52) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1051 86),Z5457,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2152 44),Z6978,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3210,(R Z7664 u52 52),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z331 79),(R Z4857 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1321 90),Z5744,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2371 u48 48),(R (R Z7130 u34 34) u40 40),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3460,(R (R Z7828 u40 40) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u44 Z569 44),(R Z4995 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1493,Z6139,Z1493,Z1493⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z7274 u40 40) u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3738⟩,⟨⟨Z758,(R (R Z5163 u102 102) u124 124),Z758,Z758⟩,⟨Z1808,(R Z6566 u34 34),Z1808,Z1808⟩,⟨(R u113 Z2953 113),(R (R (R Z7532 u35 35) u40 40) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4744 u76 76),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,(R Z5501 u124 124),Z1132,Z1132⟩,⟨Z2187,Z7015,Z2187,Z2187⟩,⟨(R u63 Z3247 63),(R (R Z7702 u35 35) u52 52),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z394,(R Z4896 u124 124),Z394,Z394⟩,⟨Z1356,(R Z5806 u102 102),Z1356,Z1356⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z7157 u40 40),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,Z3524⟩,⟨⟨(R u79 Z658 79),(R (R Z5026 u76 76) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),(R Z6219 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2776 u22 22),(R Z7316 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5216,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z6643 u40 40) u52 52),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3008,(R (R Z7561 u52 52) u88 88),Z3008,Z3008⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4775 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1187,(R (R Z5623 u102 102) u124 124),Z1187,Z1187⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z7051 u82 82) u118 118),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3271 63),(R (R Z7745 u34 34) u52 52),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4922 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z5854,Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R (R (R Z7205 u34 34) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3589⟩,⟨⟨Z702,(R (R Z5054 u76 76) u124 124),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6358 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2849 127),(R Z7410 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3866⟩,⟨⟨Z948,Z5262,Z948,Z948⟩,⟨(R Z2025 u111 111),(R Z6887 u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z3068 u124 124),(R Z7601 u35 35),(R Z3068 u124 124),(R Z3068 u124 124)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4532,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u4 Z982 4),Z5306,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2133,(R (R Z6952 u40 40) u88 88),Z2133,Z2133⟩,⟨Z3182,(R Z7632 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u86 Z281 86),Z4835,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1264 90),(R Z5720 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2348,(R Z7104 u52 52),Z2348,Z2348⟩,⟨Z3397,(R (R Z7784 u35 35) u52 52),Z3397,Z3397⟩⟩,⟨⟨(R u90 Z505 90),(R Z4963 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1452,Z6099,Z1452,Z1452⟩,⟨(R u113 Z2622 113),(R (R Z7245 u52 52) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3680⟩,⟨⟨(R u15 Z741 15),Z5131,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),(R Z6538 u34 34),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2914 49),(R Z7518 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z4008⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4692,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1058 86),Z5463,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2169,(R Z6993 u34 34),Z2169,Z2169⟩,⟨(R Z3224 u118 118),(R Z7682 u52 52),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4871 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1330 90),Z5751,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2380,(R (R Z7135 u34 34) u118 118),Z2380,Z2380⟩,⟨Z3465,(R (R Z7840 u52 52) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u44 (R u4 Z585 4) 44),(R (R Z5003 u76 76) u102 102),(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨Z1497,(R Z6159 u52 52),Z1497,Z1497⟩,⟨(R u49 Z2706 49),(R (R Z7280 u52 52) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3745⟩,⟨⟨(R u15 Z763 15),Z5177,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),(R (R Z6591 u35 35) u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2961,(R (R (R Z7537 u35 35) u88 88) u118 118),Z2961,Z2961⟩,(R Z4095 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4749 u76 76) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z5587,Z1141,Z1141⟩,⟨Z2230,(R Z7031 u52 52),Z2230,Z2230⟩,⟨(R u127 Z3252 127),(R Z7727 u52 52),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4904 u76 76),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1366,(R (R Z5816 u102 102) u124 124),Z1366,Z1366⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R (R Z7170 u52 52) u118 118),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,Z3542⟩,⟨⟨Z671,(R Z5030 u76 76),Z671,Z671⟩,⟨Z1536,(R Z6238 u88 88),Z1536,Z1536⟩,⟨Z2806,(R Z7340 u52 52),Z2806,Z2806⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5236,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,(R Z6662 u52 52),Z1944,Z1944⟩,⟨(R Z3012 u124 124),(R (R Z7565 u52 52) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4779,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1191,(R Z5652 u124 124),Z1191,Z1191⟩,⟨Z2300,(R Z7066 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3294 127),(R (R Z7750 u34 34) u40 40),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4928 u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R Z5866 u124 124),Z1401,Z1401⟩,⟨(R u113 Z2534 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3602⟩,⟨⟨Z710,Z5061,Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6373 u40 40) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2859,(R (R Z7458 u35 35) u52 52),Z2859,Z2859⟩,Z3875⟩,⟨⟨Z952,Z5267,Z952,Z952⟩,⟨(R u112 Z2065 112),(R Z6898 u52 52),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3124,Z7606,Z3124,Z3124⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4546 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5432,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u44 Z2137 44),(R (R Z6957 u88 88) u118 118),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3194,(R (R Z7645 u34 34) u40 40),Z3194,Z3194⟩⟩,⟨⟨(R Z295 u102 102),Z4846,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1271 90),Z5729,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2357,(R Z7111 u40 40),Z2357,Z2357⟩,⟨Z3418,(R (R Z7795 u35 35) u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z519 15),(R Z4980 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1469,(R Z6114 u88 88),Z1469,Z1469⟩,⟨(R u113 Z2633 113),(R (R Z7253 u34 34) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3688⟩,⟨⟨(R u79 Z745 79),Z5143,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6547 u34 34),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2927 49),(R (R (R Z7522 u34 34) u35 35) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4733 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5478 u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2179,(R (R Z6998 u34 34) u52 52),Z2179,Z2179⟩,⟨(R Z3228 u118 118),(R Z7689 u34 34),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z349,(R Z4881 u124 124),Z349,Z349⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5794 u102 102) u124 124),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u112 Z2390 112),(R Z7144 u35 35),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3491,(R Z7851 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z634 15),(R Z5007 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R Z6175 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2739 113),(R Z7289 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩,⟨⟨(R u79 Z787 79),Z5182,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1892,Z6607,Z1892,Z1892⟩,⟨(R Z2987 u26 26),(R (R Z7543 u52 52) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z4757,(R u36 (R u4 Z159 4) 36),(R u36 (R u4 Z159 4) 36)⟩,⟨Z1167,Z5601,Z1167,Z1167⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7035 u52 52),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3257 127),(R (R Z7735 u34 34) u35 35),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4910 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1375,Z5823,Z1375,Z1375⟩,⟨(R u49 Z2515 49),(R Z7176 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3557⟩,⟨⟨Z684,(R Z5037 u76 76),Z684,Z684⟩,⟨(R u86 Z1540 86),Z6270,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 Z2815 63),(R Z7361 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3842⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5249 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z1999 u35 35) u40 40),(R Z6689 u52 52),(R (R Z1999 u35 35) u40 40),(R (R Z1999 u35 35) u40 40)⟩,⟨(R u63 Z3025 63),(R Z7589 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4800,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1201,(R Z5661 u124 124),Z1201,Z1201⟩,⟨Z2318,(R Z7083 u88 88),Z2318,Z2318⟩,⟨Z3317,(R (R Z7756 u34 34) u52 52),Z3317,Z3317⟩⟩,⟨⟨Z470,(R Z4932 u76 76),Z470,Z470⟩,⟨Z1411,Z6030,Z1411,Z1411⟩,⟨(R u113 Z2538 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3616⟩,⟨⟨Z716,Z5066,Z716,Z716⟩,⟨Z1617,(R Z6399 u88 88),Z1617,Z1617⟩,⟨(R (R Z2882 u40 40) u52 52),(R (R Z7486 u52 52) u118 118),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,Z3880⟩,⟨⟨Z964,(R Z5280 u102 102),Z964,Z964⟩,⟨Z2084,(R Z6905 u82 82),Z2084,Z2084⟩,⟨(R u63 Z3140 63),Z7611,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4616 u102 102) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5445 u102 102),Z1023,Z1023⟩,⟨Z2143,Z6970,Z2143,Z2143⟩,⟨Z3199,(R (R Z7653 u35 35) u40 40),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z315 15),Z4852,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1315 90),Z5737,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2367,(R Z7118 u34 34),Z2367,Z2367⟩,⟨Z3452,(R (R Z7815 u52 52) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4989 u76 76) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R Z6130 u34 34),Z1481,Z1481⟩,⟨Z2680,(R (R (R Z7258 u35 35) u40 40) u82 82),Z2680,Z2680⟩,Z3704⟩,⟨⟨(R u79 Z751 79),(R Z5157 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6558 u34 34) u52 52),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z7527 u34 34) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4739 u76 76),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5492 u124 124),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R Z2183 u108 108),(R (R Z7002 u35 35) u40 40),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3236 63),(R (R Z7695 u34 34) u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u4 Z365 4),Z4889,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1343,(R Z5801 u102 102),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7151,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3498⟩,⟨⟨(R u79 Z647 79),(R (R Z5021 u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z6199 u35 35) u82 82),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2750 u118 118),(R Z7308 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3774⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5210,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1897,(R Z6623 u118 118),Z1897,Z1897⟩,⟨(R Z2991 u26 26),(R (R (R Z7550 u40 40) u88 88) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨Z194,Z4769,Z194,Z194⟩,⟨(R Z1177 u88 88),(R Z5618 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z7041 u82 82),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3265 63),(R (R Z7740 u34 34) u35 35),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4916 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,(R Z5841 u124 124),Z1388,Z1388⟩,⟨(R u113 Z2526 113),(R (R Z7185 u52 52) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3575⟩,⟨⟨Z692,(R Z5042 u76 76),Z692,Z692⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6311 u34 34),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 Z2840 127),(R (R Z7401 u34 34) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3854⟩,⟨⟨Z935,Z5257,Z935,Z935⟩,⟨Z2006,(R (R Z6703 u52 52) u118 118),Z2006,Z2006⟩,⟨(R u127 Z3057 127),(R (R Z7595 u34 34) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4326⟩⟩,⟨⟨⟨Z258,Z4805,Z258,Z258⟩,⟨(R Z1208 u22 22),(R (R Z5678 u102 102) u124 124),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2328,(R Z7091 u88 88),Z2328,Z2328⟩,⟨Z3352,(R (R Z7764 u34 34) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z483 u26 26),(R Z4953 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1418 u26 26),(R Z6063 u34 34),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2548 49),(R (R Z7225 u82 82) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3620⟩,⟨⟨Z720,Z5091,Z720,Z720⟩,⟨Z1628,(R Z6455 u34 34),Z1628,Z1628⟩,⟨Z2891,(R (R Z7498 u52 52) u88 88),Z2891,Z2891⟩,Z3885⟩,⟨⟨Z969,Z5285,Z969,Z969⟩,⟨Z2108,(R Z6913 u82 82),Z2108,Z2108⟩,⟨(R u127 Z3154 127),(R Z7617 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25854 ok25854)
