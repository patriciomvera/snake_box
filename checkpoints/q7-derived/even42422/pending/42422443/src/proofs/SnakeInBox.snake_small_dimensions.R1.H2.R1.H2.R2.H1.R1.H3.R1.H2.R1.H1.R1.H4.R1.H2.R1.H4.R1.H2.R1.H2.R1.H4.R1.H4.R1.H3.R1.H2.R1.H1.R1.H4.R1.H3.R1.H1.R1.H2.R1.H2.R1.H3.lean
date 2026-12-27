import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s22934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 983075) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 927847084408291392) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 68725987057755) (lf 122609640030288) (lf 68725987057755) (lf 68725987057755)) (lf 1958079)) (node (node (lf 1946296333) (lf 9664462864) (lf 1946296333) (lf 1946296333)) (node (lf 101717107957927) (lf 860278797688422412) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003074085041038983332) (lf 8707529812508821061644) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391789)) (node (node (lf 1243006692703223812) (lf 6443155480) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 614467) (lf 1004411579561197604) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 8707628904894762926116) (lf 7449731119) (lf 7449731119)) (lf 3490135)) (node (node (lf 1826977) (lf 1135039055815114796) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929465414) (lf 129755190755376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528440393833) (lf 127550328799280) (lf 66528440393833) (lf 66528440393833)) (lf 878307490117713936))) (node (node (node (lf 872488965) (lf 1080969474624847936) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 8053850198) (lf 59926672416781) (lf 59926672416781)) (node (lf 778331) (lf 1044956066809110620) (lf 778331) (lf 778331)) (lf 141304157569216)) (node (node (lf 5301985295) (lf 981863890047156240) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 105012756348940) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076870068535266164902) (lf 828739301008605196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506487)) (node (node (lf 10330428900450345598996) (lf 927827291588378652) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12027736546106338197510) (lf 1099000915631702052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722695729) (lf 8707745998485074772004) (lf 62129722695729) (lf 62129722695729)) (lf 3260771)) (node (node (lf 4362346521) (lf 95665565466670) (lf 4362346521) (lf 4362346521)) (node (lf 6510223377) (lf 1062972119954849848) (lf 6510223377) (lf 6510223377)) (node (lf 16980599003) (lf 990893079265935416) (lf 16980599003) (lf 16980599003)) (lf 13086933016))) (node (node (node (lf 1105927) (lf 138549404860512) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 76972189384712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990885) (lf 990868890009567240) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 26940249612297) (lf 113254932512792) (lf 26940249612297) (lf 26940249612297)) (node (lf 138001260044443) (lf 1004392886789505044) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742763) (lf 8707745985290935238668) (lf 7315742763) (lf 7315742763)) (lf 3178821)) (node (node (lf 14698111115) (lf 12885426220) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 1062972118746890278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986913395) (lf 882798990016774186) (lf 7986913395) (lf 7986913395)) (lf 3342709)) (node (node (lf 1466531) (lf 13825212494) (lf 1466531) (lf 1466531)) (node (lf 2007251) (lf 1044957722250641476) (lf 2007251) (lf 2007251)) (node (lf 16980599029) (lf 9003074065242245660740) (lf 16980599029) (lf 16980599029)) (lf 107214597963820))) (node (node (node (lf 1138699) (lf 79170608922640) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333678124) (lf 122609103093768) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7852630117) (lf 111055640854536) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 3422773267) (lf 12885426200) (lf 3422773267) (lf 3422773267)) (node (lf 516143) (lf 1004423673115541524) (lf 516143) (lf 516143)) (node (lf 7584194605) (lf 8707601874500905631764) (lf 7584194605) (lf 7584194605)) (lf 3408207)) (node (node (lf 121506572181645) (lf 1080969471201902636) (lf 121506572181645) (lf 121506572181645)) (node (lf 7315480589) (lf 122607894986800) (lf 7315480589) (lf 7315480589)) (node (lf 9224480056519836713138) (lf 1062950674377408560) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707)) (node (node (lf 12282290311) (lf 16912449656) (lf 12282290311) (lf 12282290311)) (node (lf 12618104422856248672278) (lf 1098987168514957382) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 974959) (lf 107214061355054)))) (node (node (node (node (lf 1138821) (lf 864793393975787578) (lf 1138821) (lf 1138821)) (node (lf 1053944579064422562) (lf 1080969471202164800) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725718605853) (lf 127558314950736) (lf 68725718605853) (lf 68725718605853)) (lf 8658067569)) (node (node (lf 86321394720901) (lf 7084369458605781860368) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669479) (lf 122604942131212) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274567) (lf 6789140486433576091660) (lf 7047274567) (lf 7047274567)) (lf 3506479)) (node (node (lf 85771907383428) (lf 131949449314328) (lf 85771907383428) (lf 85771907383428)) (node (lf 1663171) (lf 945846088077295652) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 90165322580004) (lf 16175194319) (lf 16175194319)) (lf 3490139)) (node (node (lf 1826971) (lf 105564793733166) (lf 1826971) (lf 1826971)) (node (lf 1071978770998051014) (lf 134155384815664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259515448) (lf 1062970465587003440) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 89619862126608))) (node (node (node (lf 1409392645) (lf 1135012670153392192) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292748) (lf 1135026961187274842) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1827023) (lf 1098999263142862940) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 13892722831) (lf 79172891050000) (lf 13892722831) (lf 13892722831)) (node (lf 12953526455) (lf 990868890211549196) (lf 12953526455) (lf 12953526455)) (node (lf 1621357445551800420) (lf 990868890009862156) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391803)) (node (node (lf 1946378251) (lf 981870487116922908) (lf 1946378251) (lf 1946378251)) (node (lf 1035941177349128326) (lf 1004400584578973734) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 111225898279995991999184976) (lf 1062939679261327396) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3309929)) (node (node (lf 6510092321) (lf 119858981978166) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 909834889686761540) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 8707854095871248138296) (lf 16846250203) (lf 16846250203)) (lf 837759151358033948))) (node (node (node (lf 2617368583) (lf 819734300642705424) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 122606552645640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990887) (lf 738671705165299720) (lf 1990887) (lf 1990887)) (lf 3293461)) (node (node (lf 82209907429036952849072136) (lf 131948911886360) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980074653) (lf 105013292957716) (lf 16980074653) (lf 16980074653)) (node (lf 16846266603) (lf 8560199054298754662412) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 51129237069845) (lf 786476) (lf 51129237069845) (lf 51129237069845)) (node (lf 1053955576127045770) (lf 860288695306485802) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255332435) (lf 8707691958588081111082) (lf 8255332435) (lf 8255332435)) (lf 3449251)) (node (node (lf 1315106069256880132) (lf 786518) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1810629) (lf 1098986074036666436) (lf 1810629) (lf 1810629)) (node (lf 17249050869) (lf 990902974870585418) (lf 17249050869) (lf 17249050869)) (lf 113260637044780))) (node (node (node (lf 5033287691) (lf 1134986279256424464) (lf 5033287691) (lf 5033287691)) (node (lf 11289920815357025861650) (lf 120959097602056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852564517) (lf 101160438923272) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 10403094675) (lf 16107044888) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 1099000914557960212) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 81369229557780) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211601)) (node (node (lf 270363) (lf 113257751363628) (lf 270363) (lf 270363)) (node (lf 7315628113) (lf 122608834625584) (lf 7315628113) (lf 7315628113)) (node (lf 1675405039932162148) (lf 990899676335603760) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 1597475)) (node (node (lf 12416508069) (lf 8855301946572114755638) (lf 12416508069) (lf 12416508069)) (node (lf 51133398278171) (lf 945866978798223434) (lf 51133398278171) (lf 51133398278171)) (lf 2105591) (lf 12483584058)))) (node (node (node (node (lf 1138823) (lf 1135009371618508858) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 1135012667536113728) (lf 26941055131685) (lf 26941055131685)) (node (lf 8389369885) (lf 990907373118521426) (lf 8389369885) (lf 8389369885)) (lf 8658034785)) (node (node (lf 85771571798154) (lf 8043645186436697161744) (lf 85771571798154) (lf 85771571798154)) (node (lf 135801968320663) (lf 1004403881369075724) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577798375) (lf 8707601870102859120652) (lf 16577798375) (lf 16577798375)) (lf 3309873)) (node (node (lf 12282159251) (lf 1080949679992438812) (lf 12282159251) (lf 12282159251)) (node (lf 1876165) (lf 1004423674189283364) (lf 1876165) (lf 1876165)) (node (lf 16040911055) (lf 1098968476816900132) (lf 16040911055) (lf 16040911055)) (lf 3408225)) (node (node (lf 1826959) (lf 11677925422) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 1004423675128807474) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615723) (lf 7453367412465659838520) (lf 8389615723) (lf 8389615723)) (lf 89619862323216))) (node (node (node (lf 4630814725) (lf 1080977171206242382) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 1135039055815180400) (lf 61026184060943) (lf 61026184060943)) (node (lf 106390194929471084095471648) (lf 1099005860212703327) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178761)) (node (node (lf 13892706439) (lf 783712100156669976) (lf 13892706439) (lf 13892706439)) (node (lf 11584834533905444192282) (lf 1044957718492545036) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16175145189) (lf 7231952416195958210572) (lf 16175145189) (lf 16175145189)) (lf 3350935)) (node (node (lf 6107389979) (lf 11677319212) (lf 6107389979) (lf 6107389979)) (node (lf 1908933) (lf 1004411579695415334) (lf 1908933) (lf 1908933)) (node (lf 141303419347177) (lf 91264834207782) (lf 141303419347177) (lf 141303419347177)) (lf 3375473)) (node (node (lf 105563922071696) (lf 12483035194) (lf 105563922071696) (lf 105563922071696)) (node (lf 12470512451469747699730) (lf 122608700489796) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2072701) (lf 8117477227315245695044) (lf 2072701) (lf 2072701)) (lf 981874339434151964))) (node (node (node (lf 11208417415) (lf 79172890460176) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 6375735304) (lf 35737416622097) (lf 35737416622097)) (node (lf 1925283) (lf 90165322481672) (lf 1925283) (lf 1925283)) (lf 3490073)) (node (node (lf 87970662170764) (lf 837765192095219736) (lf 87970662170764) (lf 87970662170764)) (node (lf 138551351525532) (lf 882810540257738772) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040943787) (lf 1062926485121794060) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 10478164982626875817996) (lf 864791188308672556) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6241787979) (lf 1004413778987139114) (lf 6241787979) (lf 6241787979)) (node (lf 16846332147) (lf 1062942977796210730) (lf 16846332147) (lf 16846332147)) (lf 3187075)) (node (node (lf 1368103) (lf 131956025983066) (lf 1368103) (lf 1368103)) (node (lf 1613973) (lf 1004413780866187334) (lf 1613973) (lf 1613973)) (node (lf 16980549853) (lf 1062964968028782672) (lf 16980549853) (lf 16980549853)) (lf 10939531308))) (node (node (node (lf 11476770955) (lf 8855220860888101011472) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620322978) (lf 129757338238984) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15638241477) (lf 111056043720712) (lf 15638241477) (lf 15638241477)) (lf 3162407)) (node (node (lf 14161207443) (lf 1080966172666970136) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705503264) (lf 90166329212964) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 138554371817700) (lf 909808493958610964) (lf 138554371817700) (lf 138554371817700)) (lf 3162451)) (node (node (lf 778267) (lf 8053768236) (lf 778267) (lf 778267)) (node (lf 6241689613) (lf 12818448432) (lf 6241689613) (lf 6241689613)) (node (lf 138554908754148) (lf 108857020432432) (lf 138554908754148) (lf 138554908754148)) (lf 79169333854224)) (node (node (lf 12349391012) (lf 100063611977782) (lf 12349391012) (lf 12349391012)) (node (lf 121510733439179) (lf 1044946177043005514) (lf 121510733439179) (lf 121510733439179)) (lf 2056439) (lf 13826023502)))) (node (node (node (node (lf 1597579) (lf 981890282822516800) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 113257751511118) (lf 59926403964965) (lf 59926403964965)) (node (lf 16980353181) (lf 1062972121699680338) (lf 16980353181) (lf 16980353181)) (lf 8657838145)) (node (node (lf 3154255887) (lf 8855364976076177129488) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 891789698409218060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040911015) (lf 6789167508031340363788) (lf 16040911015) (lf 16040911015)) (lf 3309875)) (node (node (lf 18143619751945) (lf 10469965852) (lf 18143619751945) (lf 18143619751945)) (node (lf 47834057990151) (lf 1062939679261450276) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974385) (lf 828752496758816804) (lf 1974385) (lf 1974385)) (lf 3514795)) (node (node (lf 2214830097) (lf 864786794020339758) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192783) (lf 1004411580903374904) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255266875) (lf 891813886658396216) (lf 8255266875) (lf 8255266875)) (lf 1597464))) (node (node (node (lf 11074183301) (lf 13087014998) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943849737030778894) (lf 107764958093380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 942183) (lf 666609712007053320) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 26939175854089) (lf 95660598984728) (lf 26939175854089) (lf 26939175854089)) (node (lf 12550824091) (lf 1098983321835044876) (lf 12550824091) (lf 12550824091)) (node (lf 1925227) (lf 8707691942095406694412) (lf 1925227) (lf 1925227)) (lf 3473729)) (node (node (lf 14698127515) (lf 95665565057068) (lf 14698127515) (lf 14698127515)) (node (lf 5302214667) (lf 1004423674323501094) (lf 5302214667) (lf 5302214667)) (node (lf 140753663541484) (lf 891803991053746214) (lf 140753663541484) (lf 140753663541484)) (lf 3539313)) (node (node (lf 417827) (lf 12885688384) (lf 417827) (lf 417827)) (node (lf 16309182611) (lf 990899676537126980) (lf 16309182611) (lf 16309182611)) (node (lf 114852675792889672658419804) (lf 1062957271447371844) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1335340))) (node (node (node (lf 1188959098322862084) (lf 9664036880) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62126769446957) (lf 122608700391432) (lf 62126769446957) (lf 62126769446957)) (node (lf 7315726437) (lf 93461709930504) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 1543675923) (lf 1080959575597105176) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1004413777510744084) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 9003074034455920082956) (lf 1941613) (lf 1941613)) (lf 3375437)) (node (node (lf 88521223348365) (lf 100063611633708) (lf 88521223348365) (lf 88521223348365)) (node (lf 7315480645) (lf 1044940128319766570) (lf 7315480645) (lf 7315480645)) (node (lf 16577880243) (lf 97861903990832) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 10847144912192639614982) (lf 983136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16443285653) (lf 1004423676470984774) (lf 16443285653) (lf 16443285653)) (node (lf 1056879) (lf 1099008059235991632) (lf 1056879) (lf 1056879)) (lf 10939727916))) (node (node (node (lf 13624369291) (lf 105562780467216) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 1004384090159480844) (lf 1499191) (lf 1499191)) (node (lf 15906676901) (lf 1062977062656868360) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 1080969471201902616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620231119008) (lf 882810541331480612) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211047) (lf 8707908119275567382548) (lf 7584211047) (lf 7584211047)) (lf 3342675)) (node (node (lf 1319067) (lf 131948912312364) (lf 1319067) (lf 1319067)) (node (lf 12249124504285802430476) (lf 120952655151152) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7986667575) (lf 990902974870536240) (lf 7986667575) (lf 7986667575)) (lf 13087408144)) (node (node (lf 15570763940) (lf 102262635233338) (lf 15570763940) (lf 15570763940)) (node (lf 9224371956933029609626) (lf 1062972121162809418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663) (lf 16107044899))))) (node (node (node (node (node (lf 155655) (lf 983107) (lf 155655) (lf 155655)) (node (lf 102816082649227) (lf 105559559422016) (lf 102816082649227) (lf 102816082649227)) (node (lf 53332555816989) (lf 120959097602128) (lf 53332555816989) (lf 53332555816989)) (lf 9445859000902036996286)) (node (node (lf 3020038157) (lf 131951059927056) (lf 3020038157) (lf 3020038157)) (node (lf 101717107957911) (lf 1004393985764278284) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455)) (lf 3457325)) (node (node (lf 1243008891726479364) (lf 131948912230424) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 680003) (lf 909817291058266148) (lf 680003) (lf 680003)) (node (lf 110620845065368920025317422) (lf 801730896981262372) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359067)) (node (node (lf 1269911) (lf 138546787581996) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929465358) (lf 129749620613168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926621122665) (lf 129749620490288) (lf 70926621122665) (lf 70926621122665)) (lf 927820693310300176))) (node (node (node (lf 1409359877) (lf 1080971125838446656) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 138546787385430) (lf 59926403915789) (lf 59926403915789)) (node (lf 778327) (lf 1044957723861254236) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 9731956875) (lf 8855419019271705673744) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136281) (lf 122604942393356) (lf 66524279136281) (lf 66524279136281)) (node (lf 1908841) (lf 882782497342357516) (lf 1908841) (lf 1908841)) (lf 3522871)) (node (node (lf 10330428900450345598984) (lf 8855364982673246896156) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12027736550504384708614) (lf 1004396186532397094) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 70926084186161) (lf 9002893903664964468772) (lf 70926084186161) (lf 70926084186161)) (lf 3309923)) (node (node (lf 6509830169) (lf 9298239972726016966702) (lf 6509830169) (lf 6509830169)) (node (lf 7583965201) (lf 1099000916973879352) (lf 7583965201) (lf 7583965201)) (node (lf 16980598971) (lf 1044936275599687736) (lf 16980598971) (lf 16980598971)) (lf 89620667007004))) (node (node (node (lf 1006706695) (lf 79167790186512) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260774) (lf 122604941836296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1876163) (lf 1044912086343319560) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 44532435656713) (lf 5771722776) (lf 44532435656713) (lf 44532435656713)) (node (lf 9224227823600260169882) (lf 860278798225293332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255266891) (lf 891789697402585100) (lf 8255266891) (lf 8255266891)) (lf 3195205)) (node (node (lf 14698373275) (lf 13825065004) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 1099000915765919782) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255348851) (lf 93463857463338) (lf 8255348851) (lf 8255348851)) (lf 3252619)) (node (node (lf 1351717) (lf 131955220676686) (lf 1351717) (lf 1351717)) (node (lf 1728661) (lf 1062957277017636932) (lf 1728661) (lf 1728661)) (node (lf 16980599021) (lf 909835981749305414) (lf 16980599021) (lf 16980599021)) (lf 102265520603180))) (node (node (node (lf 2885787659) (lf 79171280011280) (lf 2885787659) (lf 2885787659)) (node (lf 11216124835161333661712) (lf 12818448392) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7315693637) (lf 5369102344) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 5570256915) (lf 13825064984) (lf 5570256915) (lf 5570256915)) (node (lf 1581247) (lf 1044916484390510612) (lf 1581247) (lf 1581247)) (node (lf 8389500973) (lf 8707628896098669903892) (lf 8389500973) (lf 8389500973)) (lf 3457359)) (node (node (lf 14832345237) (lf 105561169854508) (lf 14832345237) (lf 14832345237)) (node (lf 6241787973) (lf 107764957872176) (lf 6241787973) (lf 6241787973)) (node (lf 2007157) (lf 1098979471933243440) (lf 2007157) (lf 2007157)) (lf 3408255)) (node (node (lf 15503646887) (lf 7084387493895012302902) (lf 15503646887) (lf 15503646887)) (node (lf 12618104422856248573974) (lf 1099000917913403462) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 974943) (lf 981880382318559267)))) (node (node (node (node (lf 1204357) (lf 878307492936286266) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 105561170116672) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8389402717) (lf 129757338239056) (lf 8389402717) (lf 8389402717)) (lf 8658067553)) (node (node (lf 702640716170477700) (lf 8855256889685120040976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669463) (lf 860285394758287372) (lf 135802102669463) (lf 135802102669463)) (node (lf 7047274535) (lf 7231862344203410636812) (lf 7047274535) (lf 7047274535)) (lf 3178801)) (node (node (lf 3691192343) (lf 1135039055815114776) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 1004418176631062564) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 990882084149395492) (lf 16175194287) (lf 16175194287)) (lf 3539291)) (node (node (lf 1237135) (lf 113261375242286) (lf 1237135) (lf 1237135)) (node (lf 999912930287337614) (lf 882810542271004722) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710259417144) (lf 1062977062656868400) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1080943082922598416))) (node (node (node (lf 2483134469) (lf 1135014321366990912) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786243596) (lf 131949449314400) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12987084341976450695248) (lf 1099000919389798492) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3293443)) (node (node (lf 11745222795) (lf 1134986279256850448) (lf 11745222795) (lf 11745222795)) (node (lf 12886417590) (lf 1004423672578670604) (lf 12886417590) (lf 12886417590)) (node (lf 1621361843598311524) (lf 1044912086343614476) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3440955)) (node (node (lf 3959660571) (lf 9298140883638609985564) (lf 3959660571) (lf 3959660571)) (node (lf 1630405) (lf 860288695038050342) (lf 1630405) (lf 1630405)) (node (lf 111225898279995991998988336) (lf 1098968476817162276) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3342697)) (node (node (lf 10805813393) (lf 131953610063926) (lf 10805813393) (lf 10805813393)) (node (lf 50033618214931) (lf 909834883244310596) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250171) (lf 8707908139066776682552) (lf 16846250171) (lf 16846250171)) (lf 864780749122306076))) (node (node (node (lf 4765048839) (lf 864770297587499024) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622125) (lf 105014500835336) (lf 35737416622125) (lf 35737416622125)) (node (lf 1892547) (lf 765702099425329160) (lf 1892547) (lf 1892547)) (lf 3326229)) (node (node (lf 87970662170764) (lf 8053424152) (lf 87970662170764) (lf 87970662170764)) (node (lf 16980123805) (lf 122605479002132) (lf 16980123805) (lf 16980123805)) (node (lf 15906726091) (lf 8707773006888699510796) (lf 15906726091) (lf 15906726091)) (lf 3162439)) (node (node (lf 51129505521685) (lf 16107044908) (lf 51129505521685) (lf 51129505521685)) (node (lf 1053962173196812426) (lf 882810541734133802) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 882798990822244394) (lf 8255332403) (lf 8255332403)) (lf 3473785)) (node (node (lf 10773348923200854310916) (lf 16107044950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 2007261) (lf 1098986069003329604) (lf 2007261) (lf 2007261)) (node (lf 17249050861) (lf 1044946171204337738) (lf 17249050861) (lf 17249050861)) (lf 113262784528428))) (node (node (node (lf 5033517067) (lf 95667175669776) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 122610311200776) (lf 102816619585683) (lf 102816619585683)) (node (lf 6778560549) (lf 1062950674377408520) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 12013707411) (lf 983064) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 860278799299035172) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 1062930883168043028) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3244369)) (node (node (lf 778273) (lf 119852807929900) (lf 778273) (lf 778273)) (node (lf 6241787917) (lf 111063492804656) (lf 6241787917) (lf 6241787917)) (node (lf 1675407238955417700) (lf 1044942872669356080) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 89619861536784)) (node (node (lf 15637733541) (lf 927841585239539766) (lf 15637733541) (lf 15637733541)) (node (lf 67626072629275) (lf 1004418179181199434) (lf 67626072629275) (lf 67626072629275)) (lf 2105583) (lf 12886237248)))) (node (node (node (node (lf 1204359) (lf 927847087293972544) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 113256140816462) (lf 26941055131661) (lf 26941055131661)) (node (lf 16980353243) (lf 1004423677276291154) (lf 16980353243) (lf 16980353243)) (lf 8658034753)) (node (node (lf 85771370446980) (lf 864770299735310352) (lf 85771370446980) (lf 85771370446980)) (node (lf 7010591510958326464662) (lf 882810539720867852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15638257863) (lf 9002749775282748817420) (lf 15638257863) (lf 15638257863)) (lf 3162419)) (node (node (lf 12282159239) (lf 95667980976156) (lf 12282159239) (lf 12282159239)) (node (lf 1613957) (lf 1044940127917113380) (lf 1613957) (lf 1613957)) (node (lf 16040911023) (lf 8707664933691781955620) (lf 16040911023) (lf 16040911023)) (lf 3440993)) (node (node (lf 8191210140627507527822) (lf 138550143057966) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6510223439) (lf 1062972119552196658) (lf 6510223439) (lf 6510223439)) (node (lf 8389615707) (lf 882806687403638840) (lf 8389615707) (lf 8389615707)) (lf 1134996725959720976))) (node (node (node (lf 10000375941) (lf 1135020366734786638) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 122606552866852) (lf 61026049777679) (lf 61026049777679)) (node (lf 12987084341976450596896) (lf 1099008064269221996) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3211529)) (node (node (lf 13892968591) (lf 864776894657298456) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957909018) (lf 1062954524816015372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16175145189) (lf 7453313345080875483148) (lf 16175145189) (lf 16175145189)) (lf 3375425)) (node (node (lf 10537361555) (lf 864786790262095916) (lf 10537361555) (lf 10537361555)) (node (lf 15570878660) (lf 1004413778718703654) (lf 15570878660) (lf 15570878660)) (node (lf 1153054011731837160) (lf 1062940778772693030) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3457393)) (node (node (lf 303139) (lf 131953878499386) (lf 303139) (lf 303139)) (node (lf 12470512453668770955282) (lf 945863686705791044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727732084845) (lf 8707773037675025088580) (lf 68727732084845) (lf 68727732084845)) (lf 89620667432988))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446959) (lf 14965669896) (lf 62126769446959) (lf 62126769446959)) (node (lf 1990851) (lf 1062939679260966920) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 10738606222) (lf 864786790262095896) (lf 10738606222) (lf 10738606222)) (node (lf 138551351525532) (lf 1004410478975811604) (lf 138551351525532) (lf 138551351525532)) (node (lf 16846250187) (lf 1098955282677628940) (lf 16846250187) (lf 16846250187)) (lf 3342663)) (node (node (lf 10478164982626875768844) (lf 927841584031383596) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7315529803) (lf 945849386612178986) (lf 7315529803) (lf 7315529803)) (node (lf 16443662547) (lf 8707908131370195288106) (lf 16443662547) (lf 16443662547)) (lf 3219847)) (node (node (lf 56628540203047) (lf 14630715482) (lf 56628540203047) (lf 56628540203047)) (node (lf 2007189) (lf 108864469598278) (lf 2007189) (lf 2007189)) (node (lf 16980484317) (lf 1062970465587003472) (lf 16980484317) (lf 16980484317)) (lf 131952334995500))) (node (node (node (lf 13624254603) (lf 783705508053106704) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177395601554) (lf 134148203995144) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15638241445) (lf 120952453726216) (lf 15638241445) (lf 15638241445)) (lf 3211559)) (node (node (lf 12013756563) (lf 927847081589604376) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268019740704) (lf 860285396368900132) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 138554573168868) (lf 990873288056635412) (lf 138554573168868) (lf 138554573168868)) (lf 3195219)) (node (node (lf 188431) (lf 1080983764853276716) (lf 188431) (lf 188431)) (node (lf 7315431437) (lf 6375997488) (lf 7315431437) (lf 7315431437)) (node (lf 2023543) (lf 1062958370958917680) (lf 2023543) (lf 2023543)) (lf 9663963152)) (node (node (lf 127555698213028) (lf 1080963974181027894) (lf 127555698213028) (lf 127555698213028)) (node (lf 9224371956933029675210) (lf 1044946171204460618) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431) (lf 14631329882)))) (node (node (node (node (lf 1597587) (lf 981891934036115520) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 1080977168320561230) (lf 59926403964941) (lf 59926403964941)) (node (lf 138553297944732) (lf 1098993765584724050) (lf 138553297944732) (lf 138553297944732)) (lf 17249050865)) (node (node (lf 5301739535) (lf 927820696129224720) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 1004411577950584844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577781959) (lf 765688907835981836) (lf 16577781959) (lf 16577781959)) (lf 3326259)) (node (node (lf 31338296188949) (lf 7600923335263932383260) (lf 31338296188949) (lf 31338296188949)) (node (lf 56630151012359) (lf 1062972118612672548) (lf 56630151012359) (lf 56630151012359)) (node (lf 62129856946281) (lf 8707691955289546227748) (lf 62129856946281) (lf 62129856946281)) (lf 3539297)) (node (node (lf 4362346525) (lf 927837188803641390) (lf 4362346525) (lf 4362346525)) (node (lf 53331750412305) (lf 105015709139000) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255135803) (lf 8707755016679445807160) (lf 8255135803) (lf 8255135803)) (lf 105564055535640))) (node (node (node (lf 13221666949) (lf 131954482479190) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 122608834625599) (lf 96218744414351) (lf 96218744414351)) (node (lf 106994141370981130044981282) (lf 738667307118723080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)) (node (node (lf 26939175837705) (lf 360472) (lf 26939175837705) (lf 26939175837705)) (node (lf 16845856947) (lf 1098955282677751820) (lf 16845856947) (lf 16845856947)) (node (lf 7449976939) (lf 7453367388276404027404) (lf 7449976939) (lf 7449976939)) (lf 3506497)) (node (node (lf 12550627475) (lf 1135002771930857516) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 1044940128051331110) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541480) (lf 1062940778772955174) (lf 140753663541480) (lf 140753663541480)) (lf 3178869)) (node (node (lf 1351843) (lf 131954281152576) (lf 1351843) (lf 1351843)) (node (lf 1089990970752647314) (lf 1004423676336767044) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025499227619420) (lf 1098986069003206724) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 548908))) (node (node (node (lf 1188963496369373188) (lf 819734300642869264) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62125695672337) (lf 108858027065352) (lf 62125695672337) (lf 62125695672337)) (node (lf 7852597349) (lf 1044928579017981960) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 1812111379) (lf 95665565057048) (lf 1812111379) (lf 1812111379)) (node (lf 532543) (lf 105013293219860) (lf 532543) (lf 532543)) (node (lf 7584194661) (lf 6272631656766815633428) (lf 7584194661) (lf 7584194661)) (lf 3391821)) (node (node (lf 10805813397) (lf 927847081589604396) (lf 10805813397) (lf 10805813397)) (node (lf 5033730061) (lf 1062972119015325738) (lf 5033730061) (lf 5033730061)) (node (lf 16846315731) (lf 882806686598234160) (lf 16846315731) (lf 16846315731)) (lf 3506557)) (node (node (lf 12282355879) (lf 16912449632) (lf 12282355879) (lf 12282355879)) (node (lf 1098999269451923604) (lf 1044943972181205062) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1056863) (lf 8707908158857985982556) (lf 1056863) (lf 1056863)) (lf 138549404860460))) (node (node (node (lf 13624500363) (lf 113259361976336) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 860277698176778252) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443547845) (lf 6051198665889813790732) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 1220629) (lf 105561169854488) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 882795693293994020) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 765702099828031524) (lf 7584211023) (lf 7584211023)) (lf 3359063)) (node (node (lf 1319063) (lf 8053850156) (lf 1319063) (lf 1319063)) (node (lf 44535523139655) (lf 122610311200816) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880247) (lf 1062960569982206000) (lf 16577880247) (lf 16577880247)) (lf 819744752043212816)) (node (node (lf 1400875) (lf 8043708263219759530048) (lf 1400875) (lf 1400875)) (node (lf 9224371956382669815962) (lf 1098989367538212938) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647) (lf 16107462768))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16912769148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 981890278326222912) (lf 129205167055019) (lf 129205167055019)) (node (lf 8389369947) (lf 122610311200848) (lf 8389369947) (lf 8389369947)) (lf 2105473)) (node (node (lf 3020136461) (lf 9664659472) (lf 3020136461) (lf 3020136461)) (node (lf 135802102669491) (lf 860280996711710732) (lf 135802102669491) (lf 135802102669491)) (node (lf 7449944167) (lf 738667307924226060) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 10537312403) (lf 1080983764853276696) (lf 10537312403) (lf 10537312403)) (node (lf 1614019) (lf 1004413778584485924) (lf 1614019) (lf 1614019)) (node (lf 16175194347) (lf 828752495148138532) (lf 16175194347) (lf 16175194347)) (lf 3391835)) (node (node (lf 1269903) (lf 100067235512366) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929432590) (lf 129757338239024) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926621122617) (lf 134148203872304) (lf 70926621122617) (lf 70926621122617)) (lf 927831143100301328))) (node (node (node (lf 2483101701) (lf 105564055994432) (lf 2483101701) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 1135026961187078234) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 778319) (lf 1062970465587028060) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 9731956871) (lf 9298140877041540218896) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023577) (lf 945832893937762316) (lf 66524816023577) (lf 66524816023577)) (node (lf 66528037642343) (lf 909804095509233676) (lf 66528037642343) (lf 66528037642343)) (lf 3277113)) (node (node (lf 1269787) (lf 85768350122012) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 105014500917286) (lf 15503843527) (lf 15503843527)) (node (lf 62129722499121) (lf 990882084149657636) (lf 62129722499121) (lf 62129722499121)) (lf 3342691)) (node (node (lf 4362346513) (lf 105565330604086) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192721) (lf 891820484734795844) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315739) (lf 1062950674377605176) (lf 16846315739) (lf 16846315739)) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 783705503086870544) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 122605478772744) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1876131) (lf 1062926485121237000) (lf 1876131) (lf 1876131)) (lf 3178773)) (node (node (lf 44533509398537) (lf 119852807585816) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953542813) (lf 1004393986301149204) (lf 12953542813) (lf 12953542813)) (node (lf 7181262891) (lf 909804095912099852) (lf 7181262891) (lf 7181262891)) (lf 3260741)) (node (node (lf 8043618171440365453450) (lf 704556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053962173398212802) (lf 105014769352746) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 990885382684278826) (lf 7852679251) (lf 7852679251)) (lf 3375481)) (node (node (lf 1315106069726666786) (lf 13825409102) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 16443400389) (lf 1062957271447494724) (lf 16443400389) (lf 16443400389)) (node (lf 16980599005) (lf 1044943972181082182) (lf 16980599005) (lf 16980599005)) (lf 105564055535660))) (node (node (node (lf 5033271307) (lf 1080943082922672144) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 14965932040) (lf 1466419) (lf 1466419)) (node (lf 7315693605) (lf 120952453464072) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 5570453523) (lf 14630469656) (lf 5570453523) (lf 5570453523)) (node (lf 1564859) (lf 1062972117538930708) (lf 1564859) (lf 1564859)) (node (lf 139104396091627) (lf 828743699055116308) (lf 139104396091627) (lf 139104396091627)) (lf 3490127)) (node (node (lf 14832345229) (lf 113256140750892) (lf 14832345229) (lf 14832345229)) (node (lf 7315529797) (lf 107758515421232) (lf 7315529797) (lf 7315529797)) (node (lf 68727597867109) (lf 909834881834975280) (lf 68727597867109) (lf 68727597867109)) (lf 3441023)) (node (node (lf 100617059360903) (lf 7600923349557583544374) (lf 100617059360903) (lf 100617059360903)) (node (lf 1794139) (lf 111063492853834) (lf 1794139) (lf 1794139)) (lf 115457138689183988937637950) (lf 12215148598)))) (node (node (node (node (lf 1335429) (lf 927843788759089210) (lf 1335429) (lf 1335429)) (node (lf 1053944578863022218) (lf 1135012667535917120) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510321693) (lf 134153237332048) (lf 6510321693) (lf 6510321693)) (lf 8658067521)) (node (node (lf 702640716170477700) (lf 819734305072136208) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617327796375) (lf 1004400582834143244) (lf 100617327796375) (lf 100617327796375)) (node (lf 6912794663) (lf 738667310071709708) (lf 6912794663) (lf 6912794663)) (lf 3211569)) (node (node (lf 5838675991) (lf 10469343260) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 990896932388569124) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 1044925280483147812) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 1826967) (lf 11677728814) (lf 1826967) (lf 1826967)) (node (lf 1071978770998050958) (lf 1004410480989077554) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056315) (lf 1099008059235991600) (lf 2056315) (lf 2056315)) (lf 1080953530431176720))) (node (node (node (lf 2483200005) (lf 113262784593998) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1135039055815114848) (lf 1433647) (lf 1433647)) (node (lf 12986944728738600452128) (lf 1062977062656868447) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326211)) (node (node (lf 13892706443) (lf 1080943083460100112) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 1044940126306500620) (lf 1531963) (lf 1531963)) (node (lf 16175145191) (lf 1062926485121531916) (lf 16175145191) (lf 16175145191)) (lf 3506491)) (node (node (lf 6107144219) (lf 1080949679992864796) (lf 6107144219) (lf 6107144219)) (node (lf 15637995717) (lf 1004403883113906214) (lf 15637995717) (lf 15637995717)) (node (lf 111225898279995991730552880) (lf 8707908128071660404772) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3211631)) (node (node (lf 12953329821) (lf 12214796342) (lf 12953329821) (lf 12953329821)) (node (lf 12470512453668972421186) (lf 1004413780731969604) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846119099) (lf 891820483728162884) (lf 16846119099) (lf 16846119099)) (lf 878307490923020316))) (node (node (node (lf 11208351879) (lf 79171279847440) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365777) (lf 122606686879752) (lf 26941189365777) (lf 26941189365777)) (node (lf 1990891) (lf 90163174998024) (lf 1990891) (lf 1990891)) (lf 3375385)) (node (node (lf 87970662170764) (lf 138546786959384) (lf 87970662170764) (lf 87970662170764)) (node (lf 12886425756) (lf 1004400583371014164) (lf 12886425756) (lf 12886425756)) (node (lf 15906726059) (lf 990868890010124300) (lf 15906726059) (lf 15906726059)) (lf 3211591)) (node (node (lf 51129237020685) (lf 983084) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 882798991828877354) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 8707773023381373927466) (lf 7718199347) (lf 7718199347)) (lf 3506553)) (node (node (lf 15369281669) (lf 983126) (lf 15369281669) (lf 15369281669)) (node (lf 1810581) (lf 1099000917779185732) (lf 1810581) (lf 1810581)) (node (lf 17249050845) (lf 1062960569982255178) (lf 17249050845) (lf 17249050845)) (lf 10939449388))) (node (node (node (lf 9597722763) (lf 7084333429808762830864) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 127550328922120) (lf 133603213631667) (lf 133603213631667)) (node (lf 15906709733) (lf 107757508788232) (lf 15906709733) (lf 15906709733)) (lf 3309861)) (node (node (lf 14161191059) (lf 1080963973643681816) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705568816) (lf 1004393987374891044) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131957302051044) (lf 882786896194338836) (lf 131957302051044) (lf 131957302051044)) (lf 3293521)) (node (node (lf 221207) (lf 6443155500) (lf 221207) (lf 221207)) (node (lf 7315529741) (lf 122609103093808) (lf 7315529741) (lf 7315529741)) (node (lf 16980549875) (lf 1062957271447273520) (lf 16980549875) (lf 16980549875)) (lf 734172510832263184)) (node (node (lf 15637880999) (lf 8855364996966898057270) (lf 15637880999) (lf 15637880999)) (node (lf 104576584825608357357961242) (lf 990902975072010314) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105567) (lf 13087801408)))) (node (node (node (node (lf 1204363) (lf 927848738507571264) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 1080977167783477326) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832853149) (lf 1044950569250971730) (lf 14832853149) (lf 14832853149)) (lf 8657969249)) (node (node (lf 85771571798148) (lf 8855301925681393827856) (lf 85771571798148) (lf 85771571798148)) (node (lf 9076653869361651925158) (lf 882782499154460684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638257831) (lf 747674509326467084) (lf 15638257831) (lf 15638257831)) (lf 3195187)) (node (node (lf 100065692762246) (lf 10469769244) (lf 100065692762246) (lf 100065692762246)) (node (lf 1630279) (lf 1044925280483532836) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 7231952429390097743908) (lf 16040714415) (lf 16040714415)) (lf 3473761)) (node (node (lf 1318945) (lf 864786792409727022) (lf 1318945) (lf 1318945)) (node (lf 7583965263) (lf 882810542673657912) (lf 7583965263) (lf 7583965263)) (node (lf 8389615675) (lf 8117450199120411656248) (lf 8389615675) (lf 8389615675)) (lf 10939105304))) (node (node (node (lf 11074117765) (lf 119859854393430) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 122606687084582) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 843877) (lf 1099008059235991647) (lf 843877) (lf 843877)) (lf 3260681)) (node (node (lf 7600842263877932630150) (lf 85768349646872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957843482) (lf 1062926485121916940) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1908965) (lf 828739302619283468) (lf 1908965) (lf 1908965)) (lf 3408193)) (node (node (lf 10537361547) (lf 95663954444332) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 122606687223846) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837160) (lf 828753596270444582) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3482023)) (node (node (lf 319523) (lf 12483231802) (lf 319523) (lf 319523)) (node (lf 16309248211) (lf 945863680263340100) (lf 16309248211) (lf 16309248211)) (node (lf 70926889558125) (lf 990899676335702084) (lf 70926889558125) (lf 70926889558125)) (lf 1134996726765027356))) (node (node (node (lf 13356032135) (lf 8855139796094808195088) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688721) (lf 105015708942344) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929278100447367282850) (lf 1044926379994693640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391773)) (node (node (lf 10738606220) (lf 927837185984806936) (lf 10738606220) (lf 10738606220)) (node (lf 16912957596) (lf 1004411578487455764) (lf 16912957596) (lf 16912957596)) (node (lf 16846250155) (lf 8707854071681992327180) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 10537361557) (lf 100061329932332) (lf 10537361557) (lf 10537361557)) (node (lf 5436432397) (lf 990885382885965866) (lf 5436432397) (lf 5436432397)) (node (lf 16443662515) (lf 828760191729549360) (lf 16443662515) (lf 16443662515)) (lf 3375485)) (node (node (lf 10847144912193109418018) (lf 138553095848026) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16443482309) (lf 1004418178912763974) (lf 16443482309) (lf 16443482309)) (node (lf 9445872513900345131228) (lf 1098999263142838352) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 131948912074796))) (node (node (node (lf 11476787339) (lf 100065222246416) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 134155384815624) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443613413) (lf 127550328799240) (lf 16443613413) (lf 16443613413)) (lf 3227943)) (node (node (lf 14161240211) (lf 981890277923356696) (lf 14161240211) (lf 14161240211)) (node (lf 12953526433) (lf 1004400584444756004) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 1044916484390387732) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 778263) (lf 119854821228588) (lf 778263) (lf 778263)) (node (lf 7315628045) (lf 122609640030256) (lf 7315628045) (lf 7315628045)) (node (lf 8121147479) (lf 111056043720752) (lf 8121147479) (lf 8121147479)) (lf 10939924496)) (node (node (lf 15570616484) (lf 927843785873408058) (lf 15570616484) (lf 15570616484)) (node (lf 8191345281055680184474) (lf 1044957722653294666) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056415) (lf 1335392)))) (node (node (node (node (lf 7158066364012550996100) (lf 105564055797824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 119853210615894) (lf 26941055082509) (lf 26941055082509)) (node (lf 1826911) (lf 1099000918718709842) (lf 1826911) (lf 1826911)) (lf 17249050817)) (node (node (lf 5301723147) (lf 79171280355344) (lf 5301723147) (lf 5301723147)) (node (lf 1515577) (lf 909804096918732812) (lf 1515577) (lf 1515577)) (node (lf 16577781927) (lf 8560054939110678544396) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 31337759285257) (lf 864776896805077020) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027736550504854511682) (lf 1098983323445657636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856913457) (lf 882795692287361060) (lf 62129856913457) (lf 62129856913457)) (lf 3162467)) (node (node (lf 6509830173) (lf 95663954772014) (lf 6509830173) (lf 6509830173)) (node (lf 62127843434513) (lf 1004418177973239864) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980599027) (lf 909828285167910968) (lf 16980599027) (lf 16980599027)) (lf 107215269134360))) (node (node (node (lf 13221798021) (lf 119857706958938) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 129755190755423) (lf 131403384971431) (lf 131403384971431)) (node (lf 1892581) (lf 909804095508938760) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 44531361882121) (lf 100059182366744) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550758555) (lf 1099000914021089292) (lf 12550758555) (lf 12550758555)) (node (lf 8255283307) (lf 882782498147827724) (lf 8255283307) (lf 8255283307)) (lf 3522881)) (node (node (lf 14698111123) (lf 12214255660) (lf 14698111123) (lf 14698111123)) (node (lf 50033081278475) (lf 1044957720237375526) (lf 50033081278475) (lf 50033081278475)) (node (lf 140753663525096) (lf 8707908129171172032550) (lf 140753663525096) (lf 140753663525096)) (lf 3277173)) (node (node (lf 1368227) (lf 12885884992) (lf 1368227) (lf 1368227)) (node (lf 1810643) (lf 1044942878508122180) (lf 1810643) (lf 1810643)) (node (lf 14020102025499227553884) (lf 8707854102468317904964) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1597484))) (node (node (node (lf 1188963496839159814) (lf 864770297587662864) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 62126769446929) (lf 122608834625544) (lf 62126769446929) (lf 62126769446929)) (node (lf 7047258181) (lf 1062942977795899400) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 3422724115) (lf 1135002771930857496) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 122605479264276) (lf 516155) (lf 516155)) (node (lf 8389533805) (lf 738671705970737172) (lf 8389533805) (lf 8389533805)) (lf 3457357)) (node (node (lf 10805813389) (lf 105558888153132) (lf 10805813389) (lf 10805813389)) (node (lf 7315628107) (lf 105015306240048) (lf 7315628107) (lf 7315628107)) (node (lf 16846315699) (lf 101160438923312) (lf 16846315699) (lf 16846315699)) (lf 3539325)) (node (node (lf 11745419399) (lf 16107110512) (lf 11745419399) (lf 11745419399)) (node (lf 65426781003847) (lf 1062958370959122502) (lf 65426781003847) (lf 65426781003847)) (lf 1007727) (lf 11678277678))) (node (node (node (lf 1155085) (lf 9664380944) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 738667311078342668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443547813) (lf 666609713886167052) (lf 16443547813) (lf 16443547813)) (lf 3162411)) (node (node (lf 15944596496403) (lf 113256140750872) (lf 15944596496403) (lf 15944596496403)) (node (lf 565315) (lf 1004410480049553444) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 6789167521225479897124) (lf 7584210991) (lf 7584210991)) (lf 3424599)) (node (node (lf 1319055) (lf 138546787385388) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 127556167467056) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 115454224498736) (lf 16577781943) (lf 16577781943)) (lf 837759150552727568)) (node (node (lf 32438747504683) (lf 927847082797678656) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810525) (lf 1099000918181838922) (lf 1810525) (lf 1810525)) (lf 2023615) (lf 16107044931))))) (node (node (node (node (node (lf 1106053) (lf 16913031292) (lf 1106053) (lf 1106053)) (node (lf 837765199679471754) (lf 8855419045659984740416) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241869853) (lf 127556167467088) (lf 6241869853) (lf 6241869853)) (lf 8658067577)) (node (node (lf 86321394720907) (lf 138548129792016) (lf 86321394720907) (lf 86321394720907)) (node (lf 101717107859607) (lf 105012756086796) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986815079) (lf 6567779557548658819084) (lf 7986815079) (lf 7986815079)) (lf 3408175)) (node (node (lf 10537312389) (lf 131948912312344) (lf 10537312389) (lf 10537312389)) (node (lf 1630403) (lf 122606553006116) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 882795691481890852) (lf 16175194343) (lf 16175194343)) (lf 3440987)) (node (node (lf 1564827) (lf 102266258800686) (lf 1564827) (lf 1564827)) (node (lf 131405532717255) (lf 134153237332016) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306077753) (lf 1062964968028782640) (lf 66528306077753) (lf 66528306077753)) (lf 107212048089104))) (node (node (node (lf 4630585349) (lf 107215269593152) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 9298239996915272777818) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1827035) (lf 1062972122370768988) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 11745239183) (lf 1080943082923098128) (lf 11745239183) (lf 11745239183)) (node (lf 1405158271937331224) (lf 1004418175020449804) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 66528037642341) (lf 76971183046668) (lf 66528037642341) (lf 66528037642341)) (lf 3359035)) (node (node (lf 1946378259) (lf 1080949679992782876) (lf 1946378259) (lf 1946378259)) (node (lf 13893165191) (lf 122606686961702) (lf 13893165191) (lf 13893165191)) (node (lf 62129454063665) (lf 1044925280483409956) (lf 62129454063665) (lf 62129454063665)) (lf 3211625)) (node (node (lf 6509830161) (lf 113261912113206) (lf 6509830161) (lf 6509830161)) (node (lf 12396716473473078771728) (lf 1004411581708681284) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315707) (lf 1098979471933440056) (lf 16846315707) (lf 16846315707)) (lf 13087506460))) (node (node (node (lf 4764803079) (lf 9663873040) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 90166329114632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925351) (lf 1098955282677071880) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 82209907429036952849072140) (lf 6442811416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980123835) (lf 1004396185324437524) (lf 16980123835) (lf 16980123835)) (node (lf 16040960235) (lf 8117477196528920117260) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 1286173) (lf 14630469676) (lf 1286173) (lf 1286173)) (node (lf 981897982089117834) (lf 122606955397162) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 1062942977795948586) (lf 7852679219) (lf 7852679219)) (lf 3424633)) (node (node (lf 10773348923200854310916) (lf 138552290541646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584277) (lf 1062972120760156228) (lf 14161584277) (lf 14161584277)) (node (lf 141304224719085) (lf 1062958370958999622) (lf 141304224719085) (lf 141304224719085)) (lf 107215269134380))) (node (node (node (lf 2885804043) (lf 79172890624016) (lf 2885804043) (lf 2885804043)) (node (lf 11289920813158002606098) (lf 122609640030216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852564549) (lf 129749620228104) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 10134659219) (lf 786456) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 1098959680724262932) (lf 1564855) (lf 1564855)) (node (lf 139104396091621) (lf 882786895388868628) (lf 139104396091621) (lf 139104396091621)) (lf 3178833)) (node (node (lf 8117288054694580748428) (lf 1080977167783411756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436383245) (lf 122608700391472) (lf 5436383245) (lf 5436383245)) (node (lf 13724936103172250681444) (lf 107757508788272) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506559)) (node (node (lf 8486322024707295297670) (lf 864791190456238134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133398278219) (lf 122609103142986) (lf 51133398278219) (lf 51133398278219)) (lf 2105595) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 102265520914490) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 1080969471739166784) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057693) (lf 134155384815696) (lf 68725987057693) (lf 68725987057693)) (lf 8658034801)) (node (node (lf 79174300680324) (lf 7600923328666862616592) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968418983) (lf 860288693293219852) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040927463) (lf 8560027917512914272268) (lf 16040927463) (lf 16040927463)) (lf 3244337)) (node (node (lf 5838921751) (lf 85767678689308) (lf 5838921751) (lf 5838921751)) (node (lf 1459221259480481796) (lf 990882084351082532) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 1062939679261065252) (lf 16040943791) (lf 16040943791)) (lf 3375457)) (node (node (lf 1564815) (lf 131953073193006) (lf 1564815) (lf 1564815)) (node (lf 1071978770998018190) (lf 1004411580500721714) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615731) (lf 990889780731052082) (lf 8389615731) (lf 8389615731)) (lf 1080943082922860560))) (node (node (node (lf 4630683653) (lf 113260637192270) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 138546787582048) (lf 26941189349415) (lf 26941189349415)) (node (lf 12987084341976450695200) (lf 1062977070374420584) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3350935)) (node (node (lf 11745222791) (lf 9298239956233342550032) (lf 11745222791) (lf 11745222791)) (node (lf 67623924949019) (lf 1044912086343999500) (lf 67623924949019) (lf 67623924949019)) (node (lf 1908967) (lf 1098955282677366796) (lf 1908967) (lf 1908967)) (lf 3522875)) (node (node (lf 6107127819) (lf 1134992876326617116) (lf 6107127819) (lf 6107127819)) (node (lf 1908935) (lf 1004410480183771174) (lf 1908935) (lf 1908935)) (node (lf 132507192107241) (lf 9003074047650059616292) (lf 132507192107241) (lf 132507192107241)) (lf 3285391)) (node (node (lf 12953329809) (lf 138550679928886) (lf 12953329809) (lf 12953329809)) (node (lf 12470404365078690807826) (lf 107764957970500) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9298289549712696230074) (lf 909834882237677636) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 927831143905607708))) (node (node (node (lf 13355835527) (lf 1080943082922508304) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688749) (lf 12818186248) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925315) (lf 828752495148040200) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 9731948684) (lf 11677319192) (lf 9731948684) (lf 9731948684)) (node (lf 16913006778) (lf 1004403881905946644) (lf 16913006778) (lf 16913006778)) (node (lf 16040943819) (lf 1044912086343876620) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 10478164982626875818004) (lf 16912449580) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5436432453) (lf 1004410480452206634) (lf 5436432453) (lf 5436432453)) (node (lf 16577896691) (lf 1044928579018293290) (lf 16577896691) (lf 16577896691)) (lf 3539321)) (node (node (lf 125355399856260) (lf 14630518874) (lf 125355399856260) (lf 125355399856260)) (node (lf 2007237) (lf 909835982755938374) (lf 2007237) (lf 2007237)) (node (lf 16980549869) (lf 8707854105766852788298) (lf 16980549869) (lf 16980549869)) (lf 119857706909740))) (node (node (node (lf 10403029131) (lf 783705506442493968) (lf 10403029131) (lf 10403029131)) (node (lf 837769598262853778) (lf 129749620613128) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443580645) (lf 1044942872669356040) (lf 16443580645) (lf 16443580645)) (lf 3326245)) (node (node (lf 12013723795) (lf 864793387331960856) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705568800) (lf 1004396186398179364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138554573168874) (lf 891794095449096212) (lf 138554573168874) (lf 138554573168874)) (lf 3342673)) (node (node (lf 221199) (lf 131948912230444) (lf 221199) (lf 221199)) (node (lf 7315628101) (lf 5369225264) (lf 7315628101) (lf 7315628101)) (node (lf 16980549861) (lf 1098986069003108400) (lf 16980549861) (lf 16980549861)) (lf 89619861700624)) (node (node (lf 15637880997) (lf 1080963973644025910) (lf 15637880997) (lf 15637880997)) (node (lf 104576584825608357357895706) (lf 1004423676739420234) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105535) (lf 13825761358)))) (node (node (node (node (lf 1335435) (lf 105564055715904) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 981897974907617358) (lf 24741897609229) (lf 24741897609229)) (node (lf 139103053766813) (lf 1062964968028889170) (lf 139103053766813) (lf 139103053766813)) (lf 8657969217)) (node (node (lf 1171471) (lf 864770301345923088) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 1004410478438940684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16040911047) (lf 765688905688498188) (lf 16040911047) (lf 16040911047)) (lf 3277107)) (node (node (lf 13745439023113) (lf 131951865233436) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630687948871) (lf 1062954526426628132) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855513644349823500462) (lf 7305739405685070168100) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145)) (node (node (lf 2214830105) (lf 8855301942174068244526) (lf 2214830105) (lf 2214830105)) (node (lf 5436465169) (lf 1004410481391730744) (lf 5436465169) (lf 5436465169)) (node (lf 8255332411) (lf 8707746009480191049784) (lf 8255332411) (lf 8255332411)) (lf 1335320))) (node (node (node (lf 13221601413) (lf 10939531350) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 14965792816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 942181) (lf 1099008066416705644) (lf 942181) (lf 942181)) (lf 3293449)) (node (node (lf 1187857) (lf 1080949679992307736) (lf 1187857) (lf 1187857)) (node (lf 12550824107) (lf 1062972117002059788) (lf 12550824107) (lf 12550824107)) (node (lf 1974505) (lf 8117396131735627300876) (lf 1974505) (lf 1974505)) (lf 3440961)) (node (node (lf 12550643867) (lf 1080959575597105196) (lf 12550643867) (lf 12550643867)) (node (lf 6107553867) (lf 1004418176765280294) (lf 6107553867) (lf 6107553867)) (node (lf 132507124990184) (lf 882796791798988838) (lf 132507124990184) (lf 132507124990184)) (lf 3506545)) (node (node (lf 352291) (lf 12885606464) (lf 352291) (lf 352291)) (node (lf 14698569875) (lf 1004418178778546244) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366109) (lf 1044942872669454404) (lf 68727329366109) (lf 68727329366109)) (lf 360483))) (node (node (node (lf 13745036271621) (lf 783705503087034384) (lf 13745036271621) (lf 13745036271621)) (node (lf 35737416605713) (lf 107758515421192) (lf 35737416605713) (lf 35737416605713)) (node (lf 1876069) (lf 1062940778772611080) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 1204243) (lf 95663954444312) (lf 1204243) (lf 1204243)) (node (lf 16913006748) (lf 909808494965243924) (lf 16913006748) (lf 16913006748)) (node (lf 15772246187) (lf 8707908114877520871436) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 10537361549) (lf 1080963973643681836) (lf 10537361549) (lf 10537361549)) (node (lf 6241738821) (lf 1004423674591936554) (lf 6241738821) (lf 6241738821)) (node (lf 16577880275) (lf 882803388063301680) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 10847144907794593103878) (lf 16107044960) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832672917) (lf 990900776048754758) (lf 14832672917) (lf 14832672917)) (node (lf 1056891) (lf 1062977062656868432) (lf 1056891) (lf 1056891)) (lf 131954482479148))) (node (node (node (lf 11476885643) (lf 102264245534736) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 860268902083624972) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15906676933) (lf 129749620490248) (lf 15906676933) (lf 15906676933)) (lf 3260711)) (node (node (lf 14161436819) (lf 105559559241752) (lf 14161436819) (lf 14161436819)) (node (lf 17248559289) (lf 860288694903832612) (lf 17248559289) (lf 17248559289)) (node (lf 7584211051) (lf 1062930883168305172) (lf 7584211051) (lf 7584211051)) (lf 3293523)) (node (node (lf 86441664369572614215221262) (lf 1135026961187029036) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12249124504285802479628) (lf 120959097602096) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8121147447) (lf 945866977925742640) (lf 8121147447) (lf 8121147447)) (lf 9664225296)) (node (node (lf 15570763942) (lf 102261024538682) (lf 15570763942) (lf 15570763942)) (node (lf 9224371956933029675162) (lf 1062960569982378058) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056383) (lf 1597536)))) (node (node (node (node (lf 1089541) (lf 107215269396544) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 131948912312406) (lf 59926672416805) (lf 59926672416805)) (node (lf 794719) (lf 1044956072647655516) (lf 794719) (lf 794719)) (lf 17248952513)) (node (node (lf 5301723143) (lf 1080943082923016208) (lf 5301723143) (lf 5301723143)) (node (lf 35737953558553) (lf 1004413776973873164) (lf 35737953558553) (lf 35737953558553)) (node (lf 15503777959) (lf 8707628891700623392780) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 84626873552489231146975240) (lf 8855301932278463594524) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12027664488512300269574) (lf 1098968476817285156) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722695761) (lf 8560172045895129923620) (lf 62129722695761) (lf 62129722695761)) (lf 3195235)) (node (node (lf 2214797329) (lf 9298140893534214635566) (lf 2214797329) (lf 2214797329)) (node (lf 7584096337) (lf 1004423675531460664) (lf 7584096337) (lf 7584096337)) (node (lf 16980599019) (lf 8707773031077955321912) (lf 16980599019) (lf 16980599019)) (lf 10939449368))) (node (node (node (lf 882795696851353733) (lf 1135026963804553306) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 131403384971407) (lf 105012755791880) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925349) (lf 76971182751752) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 44533509398541) (lf 105557411594264) (lf 44533509398541) (lf 44533509398541)) (node (lf 16845856939) (lf 860277698713649172) (lf 16845856939) (lf 16845856939)) (node (lf 7315742795) (lf 8117450174931155845132) (lf 7315742795) (lf 7315742795)) (lf 3547567)) (node (node (lf 12550627467) (lf 12482723884) (lf 12550627467) (lf 12550627467)) (node (lf 58829979607051) (lf 1062954526560845862) (lf 58829979607051) (lf 58829979607051)) (node (lf 1990771) (lf 828755793683021866) (lf 1990771) (lf 1990771)) (lf 3309941)) (node (node (lf 1400995) (lf 119860592590926) (lf 1400995) (lf 1400995)) (node (lf 1728709) (lf 1044942872669577284) (lf 1728709) (lf 1728709)) (node (lf 14020102025498824900700) (lf 8707908145663846449220) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 100066497314860))) (node (node (node (lf 1188963496839159812) (lf 927820693310373904) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11215908654132681342992) (lf 111063492804616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7047258149) (lf 107756703318024) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 5570207763) (lf 12214255640) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 1004418175557320724) (lf 516151) (lf 516151)) (node (lf 68727060930605) (lf 738671708118220820) (lf 68727060930605) (lf 68727060930605)) (lf 3359055)) (node (node (lf 10537312397) (lf 105559559241772) (lf 10537312397) (lf 10537312397)) (node (lf 6241738765) (lf 105015708942384) (lf 6241738765) (lf 6241738765)) (node (lf 16309182643) (lf 990893079265738800) (lf 16309182643) (lf 16309182643)) (lf 3359103)) (node (node (lf 15503581351) (lf 138554572243056) (lf 15503581351) (lf 15503581351)) (node (lf 47834326425623) (lf 1062972120894373958) (lf 47834326425623) (lf 47834326425623)) (lf 1007711) (lf 13087653934))) (node (node (node (lf 24740957921293) (lf 119856431841296) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 1004392886252634124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15369543845) (lf 666609716033650700) (lf 15369543845) (lf 15369543845)) (lf 3375405)) (node (node (lf 15944596496389) (lf 1080977167783411736) (lf 15944596496389) (lf 15944596496389)) (node (lf 581699) (lf 891802892548751396) (lf 581699) (lf 581699)) (node (lf 7449960527) (lf 765702101975515172) (lf 7449960527) (lf 7449960527)) (lf 3473751)) (node (node (lf 1564833) (lf 131949449314348) (lf 1564833) (lf 1564833)) (node (lf 43435743043599) (lf 127550328922160) (lf 43435743043599) (lf 43435743043599)) (node (lf 135805928259766) (lf 120952453726256) (lf 135805928259766) (lf 135805928259766)) (lf 864780748316999696)) (node (node (lf 90068884478223274941366282) (lf 8855365002464456196160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510321755) (lf 115461539381328) (lf 6510321755) (lf 6510321755)) (lf 1958111) (lf 16107724912))))))
set_option maxRecDepth 524288 in
private def p22934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4431146f18ea21bc22f2c7630bc91c963b385e48e471d942f247218ebe1792281c72d0a0510ee390843a8e3f1c7c21d471d8e3a10ea331c72508751986391843a82ef19840bb465f8cc605da32ec65f02ed18b632e8176800b18b4002462b8c560012311c62300090ac616e82b0856b0b7415a43ed88420fb21f0c42307c10f8e21183e2870310941c04385884a0e121d9c30307653ac620f842e8857107c215442d883e10b2746c1a91d1937de2138df69d0706fc7414e61834e3982716c6191c5939661848e589cbb157c72e4e3d861238f2757c46503950ace16e82b29c970c247254e1f85fe387a71cc4271c7137ee1748dfa9bd7105c6f5424385d2090a124c2e904910e462148390840f06fc103420b837e082a104c1bf04110fce21383f2869b0c241a6434786120d1a1a2c309068937960e08de4871710a41c5438988520e221c7c429071d0a56173829485330b9c14c429b85ce0a6a161c2e50585079e0de81e6841b06fc106426f838209ba139c1c104e50eee18583ba85270b9c149429785ce0a5a13bc1c104ed09c60e0827084eb070413a420f837e083a194c30706510d26184834886970c241a543fb884e0fea1fbc42707ed0fd621383f487f3109c1fc4e91860e3a42740c1bf1d01389e0e08e269d5b11bc2b84eab82ca033a754c50b0a75195620f842f0e221d6432a82dd025638240a8809700fa032a753c1211d4b1c4c327c7490c9d3a8e017830e9d43040c736830e9d3f1a84380c7190e011a7e3a4869e9d3b01340c94e9b8a1614d274cc569061e1b1c39f4e9781ba3a1274ac6490e7d3a4e27284e708a93a4602a849f06513a3e05780ab00390c3e17e830e9d1b107c30c842e8cb71afc32d4433883e10ca745c5070a0a1152744c7130e8f1d243a34e878bd217c42ea4e8585fa00bc0808e6d061d3a0e18484d708a9127624e84990c05099e0dc82669c57186c71547298e5218de38686369d03135c03d820c848f0ba412341cf837611f40e74e7f88ba12aa73cc5130a1e1152100c1b700c6080273bce771cf232fc1ac8cd49cf339dc73c8357198139f622e830e9cf706ec0f4829703cd39e61ae8e779996331c1b78cba935b0dac1b383551b61237e46f8e77134a0a944d64e77853e0a8c4de48df91d6237c15088e09ceb00e40844e7386be0d6c6de4e71837639c2363c70d0d8d192638686489ce300d40e74e6f88ea173c2b84e6d8d92192e358864a8b5f111c22485ae9cd711b424a8e4e9cd313f41708255013208d2733c0a701a1399627e84df0a55398e30682ee9cc3107c30a83a5086137061838429065125f603581fe8d271d4434940d589c213744be40cf81aa05f40674d239a4611a42328dc09a4734842308d229cbf397c6dc84671bb1397e23084631b75397607b83ba84fb0b7c13e4e5b8c661b0a716c2db1c59013e183804f01660ca271dc307085238ec59a4e5980e60d1a72bc6b30d0b1d843424e5582fe063c0664e538e2239463ac86549c9f167c2ce84549c9b06bc04ac0a701a5024604880090129392e03983489c93360c1ac8d749c7f39246dc8e3f1b5d3926724835b06b23342724cdcd06e63312723cc6d18ee0d6463842f985c60be2722c16f018d390e18381af01a6013c05483289c8304b41f74e3f86c20d6465e438d885202cc1c64e3d80e60d2a71dc055065138e62d283b507ed38de71b8db906e2334271bc36f06ea32f271acccd1ba60dcc6da4e3388da132c2764e318d761c5e38c87169c5f06bc0694e2d83520bca159c59b02620aca715c5050c0538a621382e50b5a180a713c55f01ee09ca712c0a7035e032a711c0dd0205388622f81c89c3f123402583229c3b071c02c8e1b8cce18ce3a986329c33142c29c4e17836619940e44e158c361752326c6fb0ec21932709c5d309dd384610881c6839706cc01582230395383e15e81928c53055c0c945318c521cf42b5452f8a6214bc3014e0d81be040a705c469039538260ce8177085e19743b0870e9c0f040c323c66b0e5e191a702c10d0aea380e091858b1c03194438c874c9bff142429c4dfd82fa05ec12385f9053137ee28582469bf30b7c085857704fe162c34e87610e8937de2d083f6987730ec10f821d188930ee61d822118a514f6038808a81d30c2407445378a6e17ac29e40e989ae01ec1a440e781d2039c0c947278d261d4439d438d8a2a0e32122c2e9048919ee214838c8c5f18bc33d46d18e1a1b4236ac7510da91b2e23f8df08c4b189436546dd8cae1cd436e467d8ea219f237ac6290de91b3624483208c4f189c3934567895610e42b346978c521a5a34ac6270d9919ce33987530d2937d63a986729be711cc23f84791b7d090617482408ce31d443384df18376073a6f7c48b095518fe38a84f38e6a18fa277c4f3087e13ba6f6c113022200721dbc4270152029400e83b707ee0fd426983489bd7168409c83f69bd3138c04183769bcf14e4236853a8eab1a9c3b0875485e30b6c1784de581d609ca6a3ccfb192e088c6a34cfb843e08741088c9e990b3214687821b19f5324e6978d110442324a6f1c5270a4a36aa6f0cde11b3e0dcc6c84de186c20d6c6cb4ddf85020aaa0e3c1b3038d31260de844904da079a61cc04d00a2064a014c029187200840128c7a987300a4624802b187100a60118029005a30ea6eec1a905dd) (q (ReplayFast.packedGroup 6 0x165476089d89937087464d4ecb835218642194ec183463ba2442c88513b1398e30689dc910b398c4424ea58c3e14ea4eec2f10b7a1ad639786b4938b069412b8eca910b22144ec89c513ba26f412b894c938b271475289e0938b27744de8619034e253476089c501363b2e04182269d8310ac30d8ef89d7b07f415a4ea593ba26f40d3840b1d9d27760d3815305960b1477589e0939b059471249198e461bf41f1442b93ba054c4ec8615073e10ac16582c9137a25340d482591db23b3c35c83fd0e6613841ff852b13a613d427d84fd0b4204e476983f8885727844ec89dd0816246426e840b0c2a054c16289b50b2a16f43ad8717085524664de81a91d9e09644a6480188663a94091465380fe20020a9c15313b105be0e881f482a7054c0b7865313ba186c1c98efa8ca70e7c0b7c919033a05bc4a68153139a277432989bd0c321034765843104961c6c4c886bd014e37ec35f81db11bd194e0a98919033a253416389b5025610340428652939b24640ce894d02a618544e68259137a0b1c4da812b1c8b10340428ec09bf30904123850f0419273630a89191d96054a0b7c9d9110a0e840a988851232253403f8199081a05bc12b89bd058e26d4095865382a23944388842c82df24642068e4513ba253403f819902a63b2c4e68ecf0bae025c0b7809b013226f40a889c513220b1c32985091bf226d24e6c153083e24644a6807f0332031c31d84f30d723b544de82c7136a23ac16e812b0c5a04344e64e45923225340a9825b074a185476548038cde1b22400c25b013207f40638e690b7f1a1431d43798b360cdc1f7415393c224644ec894d05ae3af44ee861f1c8a22140d7815306370e4c7844153929a103c305819d1006200421887111ca21b6c397808509c60de40a985bf005e119c18d4f0d8b5a0fea722c40f0c1639141cd8efa9c8b01fc0ce84310e221c5472884f31c8a09344c88f0b8a163c1e25b853a9d7b103c75e8885035e3c1c1cc8f099dda2712783c40f1d7a221426f860b033a10c438887150e5e1ccc2de85dd0a56093c72689909d7b06741d2825b00fe398475e871502de13cc0634f05874a09747674ecd89f63b32781cc8d193608446534f0184a202641134eff80660232113c2f1044e031a77ec0a501a53b7e27e82531dbe3afc295475d82860fe232dc5bd0cb61d7277dc9c51df312dc7084ef7896e14da77ac22319353bce098859b05693bc61b582289c33360c70c8539043214141048d4292fb25f40a8431b8c16067420784310e221cbc36d8e510e1e1b7c04284e31dd205441bb85bf0bba16442c9858f02de049c09485690e761b5438e862306820c6c1c24eef84160b0a776c0a901a53bae4a689b50b2a3ba6305840b09c639ce73984309c8b39140a84ee782720fe2772c18501993b8e2c983ee9da73a044e28991016609126fcc2450d4e37e275ec19d1da53aee0d384fb1d7a14aa3b1c5950ec613f40fe87310d0a1a9c75d82349dc3050c2d683f89dbf066c76c4edd9daa3b6e35d871708653b2e0ce840d08623b3c38889bd1ca23b2a76cc61705e1089e32086ba844b06a430c82f10d6a1a04112822706ea0db47674ed7814e0912115c2f104561a0c35c4ed58c320bc2769ce611ca7394c0a84ed1814e3ad2767c61905e238c42184ecd81360e0a765c2c7129a26d40428ec982560542763cd6906ce32a2762c07301253b0e1b28ca29d83054472984309d7f1af439c4ebd9d6e10ca75dc16f05693ae62788e9a9d6f1c5c39b4eb58a160912759c5150489195e27986569cfb1bd43624e738b7a1cbc3884e6b8d761c5c7464e658d8e1982731c3a111093906390870e9c6f18b43874e3586520cca715c62b0cc1388e0bb87248c87031c29586430e713886284838e9c3b119c74c443b8e5a10ea708c5090a75382e68384671a21382628582429bfb0ad4357871a9bf307ec15a4ddd81ee157c13a497d80fa033a32ac19d0ca90ede05183b68ecf107c704456788b6159a3b2c0251c3910be308842e8ec718247324761854637e23afce371c691d661b08e728eaf009c73e459f8b3e38aa3a9c1bd1cd51d4616d8e628e9313144be47438842390239ec17f1bf91b3617f86cc8e6b00b4705471983663882386c02f1c451c2622f8e1085e70b6c179423585c208d20ffc1b703fd0d0618083408863107c218431d85fe0c72191c2ff064509fe16f827e83b306d40ec41d5836a07520ebc1b503ad08de170823684730b8411c41c9836607220e2c1b3038909a60dc82688d7f0b6c6ee42ef85b60bba176c2db05d90ec618183b0863f0bfc18f432185fe0c821d6c30307590ebe18183ae87df10841f74383884a0e0a32fc6bf0cbd1af635f86bc8d5f1afc35746a38d7e1a8a321c6bf0c8505de38c81768cb31c6432c46e58e321b92358c7190e11190638c86408ca31c6432840058d620012337c6b10cdd18e635886388d371ac434d462b8e1a18aa376c70d0dd91bde38686f68e671cd439946e38e6a1b8a341c7350d051bf63a486fc8e5f1d643ab47058eb21c1236dc7590db51aa63ac86a88d031d6434047218ec21c82316c7610c591c0e3b087028df71d8437d46df8ec21b7a353c7610d4d1a763b0869c8e5b1cbc39e46a58e5e1a92375c7430dd51a3e3a1868e8a071d4c28146e98ea61ba2346c7530d191c763a8871c8c47) (ReplayFast.packedGroup 6 0x1be437986390d2a189c02d80590d9a12a4255811901360ce41be860f000a190c12a87e294bf292c1938a5e9c37386c0e34bf1884a02840bb484990920a844254a5f983e18040c783c914d20e3c6018f9906be2f92323c0dd0c8d18ae315866c864f0c9c52f8f9914d317dc0c383bf07920fda52fc327079229a41a8833114be2fc4300818f0bde05fc29d80d316d603142938f9d914e0e4c44c4c1f85ce0ba424fc49f00aa079a534c331031e05fc069832714d2307c0c385f707f217bc300853b16ee03142938899114e3d9c4514f9b805a04743234f9985ce0ba41a283471f2f111c7cac01103cd0c9e300818f05ce0ba41c78325064e079a7c9c4cb1c793e4601981611d893e2e244831c91df0fc471e4277823a23ba07bc2e505ce03dc2af82769eff132c2744b3f941e0a8c4f448ef85ca0ba417188ef11a607f445f4b3b85ca0ba47c14b2b92c60a7c4ac4b2585ca0ba473346998a8e037457582670d321a4c324873b02020a942b44aeb85420a7c561c1011d2a15a2540c15f0599292e7c58f911efe2bac7c98a4b0bee0b942f782e31ce20b3423e81650ba9292e5408b25158602ec5254ac39f222cec5958ac3031e05fc52580cb023a211a59dca81164a2cfc7bf8aeb0c02063c2f7817f03de292c0658b3b0a6a02ec29088829f270b9417182ce9f230b9417182cf1efe3e145754f8f8aaa09c27c2cf8d05ca05fc0c382e30ba63e127c6c4791ce13e2e7c582e505c60b327c5cf8b05ca3dfc57580390bee17bc1718df108f2058c2ea82ce9f173dfc5758f898072073a7bfcf7f1f0f0b9c17182aa9f0b059c1664f8380e2081a323c1010c8e1c62191c489008e0c8a7c0c02d0202191c0e44e7f891239fa7bfc1c303e13df6396866a9ef715e40878f651d3f3a7c1f14f3f89fa3cfa16ec2dd0b2a1c82359c69d0d65089e30b81a504ba089a7bcc1bf037a090a2acc55d0ab13dde43c83a1137116f62ca85bc9eeb02040cc81509ee715b42b78e7893c302844f04f718aea04341f14f3b834e026c79d84329edf386c0e44f6d828616b41fb4f6b8146029400e4f698afa0a6a7b3c3ff066e0e4c6e44f0f834e0e6c7874f658af2043c13f4f6383fa08927b0c40f02a13d7e086857507c13d7620784df0cb51a8e2198cab0d461c6a7aac071012503567aa80d512f13d6e0ce812d0806394e7298eb09b630a8c6d84dfd8256067418d85951bf932ae151810b0aee09fa647cc8f044608846864c8f9956087c6474c899eb6328410f8c889eb7088c1108d049eb332e410e8d1a9eaf34b46c5821d19ad3d5606a84e314593d4e2c98e729e63068c0914dcf8aea16224aac10b021a25526d8c10b1e6103d673b87591b620dcc6e740f181ea03c40c9492b881610341ff892a919b233426e88c89ea3138c270890a9e631844400c1a310013c6e00380110125226e78d88a90726226a78dc3a1072e28624eec60d0b2610144ee4f1385ca04dc0c94c4981621424789470598921c124cdc20b0a1a3c6a114c99b04523cc47a7c39514313cc61cf822984523bce7a78a2a94373bcc51588ad0736286a779cef3074a0e7450c4ef391520e6444d4ef18a2a02cc1c74ed5821e3cc2500c1fd1de527e619681f893eb01c433f499b84523d34340c1ab1dd919fe266820a8453186c77c8f51059606ac04a8ef709b2139434182c90cfe08a4505897b1342286412581fd014227642e986871a8a1a0477842298726266c5008969049606a406780d300fa025c1144683841601d403880d08cff27e41c989f4846b06a476a422983fa08a433f86830d0a1ae411a85d905e13d4630d8f5107260e8477c889a9ea322a41cb8ef914313d3e1c98a1a9e9b3d34454839f11593d361d083a3145522160cc860901022212398c7210e6118fe31f80c69e97043c2bc81770d4209f271bc41f021a38dc2194f3d9e7a04f41374f49808a0762799c5151e653d1e120818b05353cf67138f3d04e13d1613884411ce13d0e26a820c9e83164c2de4f3f84aa14aa79ec55d07ed3cee1c18f398dc61c5279bc0eb04dd39ce3058e7283bb07741234f3586160c241fa4f338166091a798c57904f93cbe1c68e811d653cb62f385eb1e570fe4794c1850cf53c9e15482f90bd217ac7914f258d521a1a32dc12b0b2a196c0a84f2183b6090c12085f91e413c8e0ed82471e43062c14c4eb381663aca78fc1d1094607da78ec18501a53c6e26b867a9e330c9c1c54ecf83523b3a724ce491acd1d76105820709ae1d7278bc4791be13c5637e87129e270c9c1c74f1185e2054432c86ba9e1f026c063480390060c3a442c4dd11093c2625b85091d493bee37d870f08653bae099813500391c1614682728dc31c1437047318e6214aa769c4b70a693b0636f83829c330cdc4f0c501070515662ac860293b3140411a49d3807237c24dec4ab136b189c33349918c46253633281c6910b026427e86428857026412880c68637103c3058430844b04ac2ca82b482a727641128153110a06ac18d422593b23b044de8153110a06ac215894d13a62784164861b136a02544c8824b03fa08946a18e191ccf133410449d3929a3b044de81a90c323b4c0a98885035616c4774840b09c60b3c2c685931afe10c409b89d304961c441fc89910db60cd4733807d06ed3b4e0a98eab11093b060a982cb058a27844a689b511d6))) (q (ReplayFast.packedGroup 6 0x2f627e0c35b17753efe10e8b669f7b13342754eb79d6e14aa6f7cad906be2b82072c3e701c9308e2aa8c0981d609d25fac4750b9e2c725e0c42708523962558c5451d2a38321eec3dd178237bc5fa834f18110f766048c2315620d541b683dc9847109c2148e5917ea0d441e48c228e173a242c54707884e1abe70683ed8ad60dfe0a3837e87bb0f745fa40498a8e192c23382fd0e1a03742b58569032e04b4702826904ce10241f6810b0e0e1c2c34f86af0cbe32ac02482249f7710742138429143a285c0878f5f013a1bf432e4fb98a8e15aa298c5310d893e5e21e8f969f6f00f46f84fb5884e10a41a38345002a11341dd4fb3802239ea617c427085201ec26b834c87bf155413a43dd9cfe30ba1bfc5b108350df61ef83dd06fe0df4711409f873e23fa04ec09d013e188a7d8c7470b153ebe7888f8d02cd3eae23e8e709f0b109c5464f45856e0b3279bc29b05553b967c485d49d2b3a542b549d98142276270dc5ff0bda14ea6f7c4270852396473f8ab106e630ba296ceb70a592a9e03884cd09de0b1c1064a9f9c36017a548c44d09e103b607683ba95132a245584a8d86163972544cf3708ba3b9473f86c10d921b0c54f86710d26192c31c866f0c4e2aac6f783cd14f22a345488a89039229fa544c1e91512290c541848b008a28fe2548a3f00b12a362c38abd1cde14fc2a98555154e2a3406f82670546040254dca9b1d222a0a79bc031005e29fc53c8f1188f2274a772ce7f153e2aac1e6830f005e29e273fc4270852396e26583449bdf11742148e7f15363a446f78a82953f0d5c1b88a9e9c0b152c2ca8268986705e47724bbd8096075a5d9ce071d5d2ebe19881f8972b132c1314b8b8b420fca58ec4cd09e12c5e26684ec961b117c0e34af389960d22575c48b008a075a568c489008e0c8255fc48b1e912ace24484aa951f0a0413946758d1e19d2401c015012503de07b862f0ce710dc1f2c46b07c910de2358031100503de3178069064e0b9c1718b8b15262b4407b827b05562e5207bc02d01ba0c9c54780f683ab11a42a381c904ce1a4c33240f781ee19940e48437086a099c33981d481ef19c434980f6951f2cec7d54a7b83363c42072c0e514f52a162358031038d29ee2a683b294ef2cec5a54a69899613c251fc25503ad278e309858905e61af43a7469b84d21a6c331462f80d22bcc57c8a7b05ca0b8c3178a81157d18be06e89e30e7e28fc58e85470c5d28fe17282e3147d278e32489e2947f0b3c2e885cf161a0dbc58b49e385ca0b8c3868147059918be233802f05ca0b8c2b585b105a6051c7504049836a019c02480048b0b396c02d411b8c5e1b2207bc1d50872099a034c069023629ec07b82e505ce3cdc138855505ca0b8c166816507b5046e17282e7023609c422085851ce22ae22c2c2e505ce09bc1388441089a0ba400a820f0a7e035c7d78585064e278c51f8e7115262a14543822f005e0b9c17482e3130a2bac4c44a3f9ce229da4f1c2e505ce09bc1388441089a0ba400a820f0a7e278c2c28a3f1ce22a4a51fce7105fa0c9c0da8a8f150a07bc2608a3f155a1d5c2458e6493c7278c55982e505ce3d124f1cfaf13c528e633881d693c70b941718f85059d1ac608e8e848b0b01a42c2846708c22be45498f8d178516160348fb308c6046c58e8ab91f1a30ca034c26500d211ac2348a6887df002c00a808e87cb00c40e442d9802a0232034caf700d1098e2e984f082370b941738f8e80d33ebc1f280f7177a28e45498bb315a200b47d88fb3023607242a280df06060c9c0da82d90cca19b433586f10c921cb41d883b31c1a04042b4856b0aea04342c98409025a065c303858b1c0a1d3402286b102ee188c03483ee8237151405b802d01be0b9417382e303921994336866b0cd21bc4324872d0d1e0ecc70681010ad215ac204811b0546161415289e316c62ebc32d821f0a4a098a7d8cfb116c53ece1328a689f630c9c17482e316762d2c108822f10ae24cc12e84b7126d3ebe17282e71e6d3eb62c3856887cb0f9401888030e310f9607b8bb306062a4c193848b036a0b9417382e904de3cdc13880d7002a2b4429f844d005a083c38c8b4b0cca1bc438e83b3098213141f28bc31f262ea27d5cb4b045e2d8a7d4c223038d3e9e2448047095201641ce83209f4b122452fc5270951265e1268257132d295624484a89497037c706856b08120eca193ca4b064e295452f4b9b82be024a52aca5505ce0b8c46f4b49804e0c3c72d805895ef00c456d4a5583da2e5417382e903da2d7c52a81eb15ee00c424a81e7008211ac5a481c7173619b25a4c211183e2d225cdc63700b203145cd46618da219827d1c0bb11053e8615182a512a13e7e42c8f99926209444a04f97888e13c260fc2e505ce0ba41048f97040d297e1938a5f14951bfe30085ef0a751b8e37186fe981b11342744c079c020482601c51909512ffe2658e4a97cb011c02d4bd38b0e054a5e4c44d0ae12b6e40181c89543004c0f34a6985ca0b9c5e48f8f1715298e0b2808c94bf307c19949bd89ae01ec10747e38a4212a219cc0250e310c9e525832714be0ce2366c6f50d9d190e22f89bd0e310ce660f8bd314c6011c17f818f0c020e3c55082e906620efc1e883c9079e29a46038bff15b6300c6068e590912037c2a2802308b62f941f3835d0766) (q (ReplayFast.packedGroup 6 0x2f8c3258693157a0bf44b980fb1476107421383fd07b60c2c1d48e5d090e0f640dc80498e1a3a64742856b04ce05240a58049081e3eea323c11d03d228a20a6c14d1ce228422b4c4291f811536517802508be07242b48a5d0a9a2f8c2a28647060628bc012845f1476010420e84a30cca19b433586670de21924363872d0c4e1d5c25484ab157a14742c083d1123206222a6c4a30a9a1f52323c42916d23a44593454d92e615a452e8a2f004a117c7cd872307b2191c0e481170cca1a4c378854c8e4728bc2b48a5d0606117c02084290aaa0f3c55e87570d86189c73787231d222da43f18bde92ef0f3c55e47238aaa39bc22f8041164e2d043f189b512ed15a62b483c117c515a6213830b1cba0f645638a2f067219ac396802512e6075433386270cca1a4c2a3845f1476010420e84290ad215ac3238a310b0616046558e051d221a7c5b487230a3a12a2563c4a307860622562c4b9097e198c5994abd88523f1a2a6c54d04ce0ec47b285791d3d25ce06f80dd12e629742af83d894632cc4517802508be072433686c7061e0cac5974977966228bc012845f161a3ea410c8a11164601c415b820d04ea111c0098dc092e7109c06b80df07762972243c4270a8a151c52e8e5d07b1120e22f8977136a07221ecc42914610106244848b094601047e48a2f07b210e61e8818887b31224245848317c601047e48a3b090e121421a8439083a008c1ec897303921994336866b0de219243968919077e297254dc20d0489246606f83b102020ecc2b4856b021a160c2c9891887b3122c24483d900823f2452fc32b03d22cc2241c041079e3f22020ca5f005e29e44b9848909160f6421a848303d22cc46e08e3b008228bc5a480c5164d2a26017830f0d821a4c06e826719563a1251dc42914763a4451a4a79886a2b6a52fc4350946035457b8972949b3df40e44a31971e3a4459443d98916122451483d91f0a28bc518802314ba037c5264a5d88522cdc7488bd4946328c425187d49463122c2448a2917a62f8a1ecc48b091228a41ec8ac51462297c0118a5c94bf0f645628489091628a45188b8f01ba28bc526c11d0912122c21a84390d6204047e48649079e1cfc7d68be29463122c21a84291d222ca4526832b01ba04747428fc887b3128c07d83d903f128be2148a5d1d222932514c42917323a445964a27928e2524201890c942310a454d49a38ce218c24cfc18901d6267c019815f0211267e0c4820115120f4454b4983889a1104278497388523f324a6c07104151f561e981888beb0d3c602418981aa0f74560818915ca17d422f83cf15a600c418786c30c4e1b24337847512e62b1c3848aca8beb2ba42fa8427040229e40c48ae51f262b6418083dd01aa2b0422f81b3158a2b743ea8ad308ee253438f8627159625de22f8a5e92e7117c56284cd180613b24a6c18915ca17fc2f684b90a7613b23eac4271f260d3c56c4189840229e4213842903120d4c56e4663884e10a4039834c8313396456c40d587b2062406a8f8d15c903561ec80d50cc62b4a06ac3c901a9198e1ec84290312109c72c835915b117d621385450a8e2b7c5468acc87b30f3406a418981aa08041e68a7881ab17d42f683d90cc63b9433183d9040203543ea894d0bfe17d40c8818902be39c40f4824705ae0b5421f8441055239d46f280151ddd25365558ab70b6e3e2455e47d59f121f542f68181157a057c17c82d68fab17b40c082f9129a16dc3ea8ab6929b2aac3eac15f05ad03b613982c281ab198c1ec85ff0bda14d401c83dd084e073c06a80ed0faa2e245b08587145e0ffc51447d5830217b417c87d50a4230dc5d085871306096450847d581da109c51383ff145903b66138b7b18562e7c2908587146103562ff819103d2274c1238457087e110423f80ed01aa309c5bd8b39177629ac29080451302268c1268b4881ab06442ff8247084e10a41a287d5129a25cc1ff80d492e72fe41f38c18929b25dc513824f133d1f565b6835d1709198e1ec8201084e10a453c8ae515c239641ae8ad887b308047888f8d14f1080656a8e7f04020f643ea83c90cc51f5610083d906ea2b82331c37315a50f6610083d106e60db45d8420195aa2b941008b1b084e10a41a2843f13a5080656a83dd0cc625cc1ec8ae50faa08047da8c188fab10a424584891fa108064a68c2f0faa117c0d984270852080425c8344929b30bc3ea802b08be2532100c3030cfa1c74100854d0a8a0ab45c98c23186d0f661ec8b4715952d6e0228764968f0f641ba837316f60f5c5b3497395aa30bc1ec8b468fab088c10b8b5a8cc739fc56a43d995aa39fc1ee8def0cce189c22f8ad507b22b143f18ae487b317fc2f6853507ba0f346f78665043a00ac0d9842708523ed41a3834500c2004425c84471b820f64290896f12e6259c3ea837518263f2c5ec43d98cde117c0d98c2718322f7c1b8830309122f1c33183d90a8a30da6f7c02b08be08740e34ad595aa0f346f74fd197be3a445a04fcf899a08327e6c48b09123f065768e91160139ae0d486191cd60bca6f7cad515b20f241ad8ad295ab3f046f74ac58852122c2448ac51d222b527e0cfc106be0dac5f34fcb87560c643114fc98852122c2448fc7965e3a445d34be388522d0c7488be281db109c0764fc197de0f447e04fc5843a2dea7e1cb391d22) (ReplayFast.packedGroup 6 0x19d412f40b9896a02e45c24c6f86c20e0a62ac06f02ae024a611c4b5170b308c5c28d2c984714942908d268d6704ac37d42ef99561acc1774c03813a1cea5eac2bd00ee37e25e0c2bd041902e605c894a8e8b0bbc7d886b688fb068470340b99cba11f423985eb01721d1417c8d3b02f614942fc8c191b462f546f94745817211f472e84730a4a39bc6d140b988fa397460180b905ea07340f4852398462f0205cc2a903d20a74239847f02a602e462a88bb036a31bc17e84570a4613d442c893d1832067c28a894301361d1205cc8bb053a0aa40a984570171030603083488173148c27a87bb0f6e216449e8c190172030428a874512853a6626e894e8e8b1094085857705be162c3b0874d0e8a194437281770d3a1c8409088eb01b6297425e854b8a961234157869a980707a40e685f917b22504129893117c7300c5f14e759d4e10ca72ec47d0a42252a6d5c2cb012114a60d48e0688fb11f44a584730a5236ac2f58e5d1a7639be0a98e6192820a9445d4e5d88e617e42f58dab17b20be40bd8df30532076c60c4df382a622ec151893c9a7b06b40484529929614a405b847318f207a469e80451be6115c5a4474b81ce0422294c47318f20a7427a8bd90552054c30788591cba0314294874a9cbb2ecc49e4bc1978238ee0c580ca88fb11f44a54c379c9a30da71bc0a71726034c3ea82b702f63cda70cce8d1c621afa703c6191db61afa394c72900b12d1e7258dcc88fb2d1c23e4d3b835e0be223ec47d0a4e34ec0a94deb92c6376612e88669a7736942c38dd8968f2d1c0678d3a8b37166c7204dc184aa24e269dc52710b2323e66880bb18ed3066498825510b12d1e5a38c1905ea07340f48c23887e10f46118c379dda145a611c43f17261f5403882c5012530660e682d917be149c23e847f02a6306445d42d982be0b640844c1987b60ea44a48c0d8c8e25125f1cb93014e032c155817b03563d1414d4b4783d2149c23f8bd917c602dc5a34c03888610fc2ff8b93014e1f54038809302ba3c4c6f682aa97e324c45f1c253128124ce499825504a62172499c93304ba215a5efc165012103c607883ba97b3250412e885897ab076c14c4bc1887e10f43008c330196247c0538516976715dc2c54ba18736259a5ccce8908652e4e0538240971f1c54294c7330a5124de1288936970b149c6944b6d847a145a5b4c0a716c306ac0694b479b7231dc5a08d3a968701c40474b41804e2cf60228aeb1346016259cc10d10012cde2a380dd04d12cd60d580ca84cf03741334a3f808a1b0436486c30ce218e43138a3e966708f410443b7830a0eda598c02b17652cbe22e86b0965b108c7a54b29834638da0eec0af03b92c9e22d8fac94f300c453c47e388b21f8a591c4011ea52c6e1cd8f3a8e0b01443824b0d991e3d5a576c19d1ec122161d1888495d3185c76f4a29834a3c02247c48f14511e860ce87a08c7f069c31f470788061c1a572c02d03912b7e22e8ea295bb0b845f8437981423862098c13106f110ae0d2842a95b7069c782442f883e10ba56cc6110ec12a0e10d8a829423187c17c41138226284256ac02516190c6e0ce831a8eaf0bf43ab4749836e1d2239ac1b30e691afe30c86be959b02a47104acb884e37aa024c04916792b1e3e483930fa12b160e081bf157b0b3c09bc2d7026e0b0a558c47f1ce12a0e03184c103fd297e24784910c0529762bb827c947707c423981f6946b01c40368244946304e41fb4a2f8bf217cc2b08e8a8307060c0bd81669453131c23684549423078414c4a07835602940c949fb81ba15324dac48b03ad267e42c89430736252248fc4290152064a3d0c4031d611e7e3cf87a108a9246e4cf8403123e0e6448d499f93f60e6450349778a7607d428381e692e73e3429b49198a1a115231fc25501320e9431f8e6091d7026c1ce84fb07091f56038820c8e4717ac2f985d48e0f04b437dc19d02a11abe3088dce8cc700b455842678a8e099a323c61103463bec7af45698aaa15c22a6c02d1c0e0722243cdcf0df61d121ecc4751cde173c606420193a2275c0a5c6111eb5012625180490312080454180d515da0f0c59b845f0366052417f804107b22d0c2a283d1165e052c18786c1079a1bc438e8b3909722b143318b411666267c0728b2887b3128c02487d4829b00246f8404987b22cbc251814b08ba0c3c362872d0d92192c0248b37029a2ce41e58b430a8a1c1a1ecc3c91672053659a835116662f045418e7f06da2d02024c049077e2cba024c14905fe128c22e814b061e1b1439686c90c961b0434984270616397459481b90752053451a841d077a0f0459c8b430a8e01220a6c42701be037459b8a8d1651052e017803101aa2bb20a4c14908b62f8c22e8976829328bc251854d0ad203540a4814b023a297c514414b8292052c5f1854d0ad205340f48a290b0e23aa0a6c32b1661052e1e78149829a29741e0814d14ba10a40a58e91157a0bf451787570d8a1cb436486c1094615342b480d5004605241de8b38829b0f64517854d0ad2128c06a8abd05fa1d5c364864b0852052c748847d12e6008c08183cb029a2ce21ecc3a902960c1c55e82fd145e1d5c362872d0d92192c251854d0ad2035401180fb084e2f8c1ed84870d5d052e55e84a30a9a15a406a89731d0a2cc451784a30a9a15a432380d48293)))) (q (q (ReplayFast.packedGroup 6 0x11b44ab84790552076c0f94dcb8732217a6a9c1e512ad353e4a486a31279038607088829a9b333c2c38cd2977b2ef412d825512692ef6437824f10c519d633a8bbc8ca3042c3078db11e62149c328874d1765335e16584ee93e7213c12b88f88c9b0a9414f89f2824719340914cc9854a11f264ec39903461a3207dc0fb07b5323e0858a5c98b7222c12b89e8986f27b44f78393186d315e50788f91412311630886a2986f27a4476847d13dd1a8e0d186a2968f1854219443b887615aa54fc1db0555255e541805308f211b449bc95703e924ce4af88bf034622fc4af895112b6258c30a83990d451ad63a886b51e81148e291893310ca24dc4b04a839e0a28e65f8894a912322fc45c8253119103065ea819280a7111406088911c9a111402981c3096a07d4448895783b60aac0fc46438912190a448c44500a6070c06084b503ea07e421f843d0be6145c76f80ce8d43039c08a468f8aee0a8c2c5468d8c2a2e3c219438588661c4c387869f0dbe0e144ab89688c53009454f41cb873236c208fcde1197232c41ac8cb28183014c0e1811f096a030467d843f087a07d40fc823d0a46082c1548f948183014c08f894b0182087c10e84b50d41030606085151831030621f843d0a2e08b425a868d05d6070c22b81f5047a18a429081cb0cca19a433e868f1122327426080c08c5310fc21e8517045a0bac22b8629186e071c334868f191e097a4abccab12a52246116823d04be2a0c05d8c5a8d1b070c5ec821f043a12d43468b0c8d43335c346c52719a107fe51c86648397071c0e5802518850306541874903fe03046644629804a00ac622426192b6097442f411f80a622445a384b505d6070c22b843d03f207d414e82a903a218a40f3822d047a047c10f821118ae220c0628d50823f2324432895712fe09840cf8cab02161a3435086670ca2071c012802d023d2d1e0298891096a070c21e81f903ea0aa431481e7168e087c1088d4c8c5318042ff800700220134028808b035a18a262bcc5d047a315a6a6c1f5047a35442938d52912322446a785230a2a014c108821f096a070c0fa823d19f23542448cd4f00a6096c291851504b2223c108821f096a070c21f85f303ea08f40488e4b17be055c6a6833707f222426a7c0531296070c25a81f512662d1e1168515047a353c61b8b471aa130de2938c3718f1353e21f84570a4a148463a8d4f004a071c332867d0e92392c6e54b47887e31dc6eb80250e12199433e8749168d2ef62468bbc9ea705943914df992a2097442d46798d7a1afa0f2c1af0cf105b67b78058826718042ff8ded1e26064c6fc813303ca00720a7c16d029d3d1634f8a5c9a7b3a44027824099fb270c441839b13ad32667a5825b1bc52cce12c825b112d21b610a8cfc8173059416b405380a602e421f843d0bd617e44368d3d05f234ec0bd8a3b193211cc641823d1666082c15b8011052e079a64cca3b03f23d1464c8f531bc6076c4cb4f5384b6093c7a581db10d53d2e0a98847054621d27a2c43f087a18042fc823d16660adc7d9820a9e7739747534c99993232e41098d489933088410a8c989a7b033c2918a3b0a2a08f4641847f08e63a44199486d80a617ac43682f91a7634f26f1c15313560a8c474486d80a602e425a8de28a47148c12c825b049e21b26f1c1f908fe28ec1998de3168214547484f0596823c0612c824f1311378e12c824f1922237c0ed89889923378c6d285211b45320e6418c909df7012c4da46d180de1b42645cc8b1a4104d609a813f05a9322e1108c8a9ddf34a41108c8c80a712d40294c23881e3862029cc2300a607d421f843d0be6033c77785171dbf253405480d3035606bc0bc8ede9ddf17cc053823d1c9a034c0bc81ab1dbd27fe504839313fd3b7e1668ddf058534060a182c29847014c61180b8992334041098c90984712d4611843f03ea3b7c4cb823d1dde03144414eef98a6312e10a8c4a9907088410a8c829dbf34a42a58221047a253464642ef8c2606841774cf99f3a2f8e12b89ff073628222a5cd29042a33fa0e6c1a10e89014e0298cf900a602e40e68be31681038614e84f50ffa26ec0a987f913ae270c154841f034e184404d88e913562c6c2198edf05be042c2bb87130e1e1a7c31687211956297407084c30a95014e0e680b91d4e0bd423f8473066607a40298515132d014e21f843d00a6145a76fc15313ae270c30881a707363b7a772c257141227fc50781a701360e6c3088edf870a3ce42194bd5830a2f541204997932e220a753c9bb04ae220a67cc2f50cf12d064dd824b131d265e126898e8a47265c44a824b10e1073614e80b903d2073467c82f50552148c127825b168221aa74fc875108e22040a9810b0aee36c430a81a308661c4c327869f0e8e0484655858b167b008c59e4b418a2a093c12d847f1681014e28a86010bfe0ca4027801100a52d0643a88471102054c43d810b0aee18540d18399100210cc389869f0e8e32ac2c58b410a4236e272ec25b04b221e267cc0b9049e096c12c887917c6262267accf919e92f8e0e681e90bf22f8a67cc5270a4a33e267accf70a4233d270fc5770216388a703c611034610ca05cc0b91295349e1c9847c986f03141ca885e8da3055c04542d980660b6233cc43f087a30da029c0531bf2383c12046758cf21b4470f41d783ae) (q (ReplayFast.packedGroup 6 0x1414029852f0ada1f02297c4190a1206ac02986010be617fc2fc87230a5e332456387bf019e034c0448e7103ea3dbc1408305145e3a2c1dc8f6a8d7f09f402987d30fae15e432a8d270a26259a159c6a30d22065413e8e610ee20aac4a0894b0c22014c35f8e190d6e0ff43a387bf0ac615b42c4857705651efe02986010be617fc2fc87230a5e0c640fc47718d223984351827d00a625043b882cd0d7e1adc37e8e190a0e142428287bf0f83349c3e547bf8be617e42b6826d0ac20ea41da8f5f12d6100c487477192221cf62068e188d4709f4029894b0d3714141c2465d9e8a197234bc18b01a51a460ca827d021e014c4a585eb0ceb12dc0678e711f610e162788ef685671f043df8e8a84c30e4c4a1419584fa043c0ca893505660e1433a82608d17068c4ab8e890d2d19d60ca810f1f310e166f08842856724e44b1426190ca21742848db11991075e1c28674832b054c4a488bb10b21a2c2f582f902f605e40ca827d00a609846f981d71295098613e85eb05f206544a5850902f605e402981d7133e1a44744895683af141c28485050bf20a5c13281d704c218442f984f51286267c49f8b1b12ae0cd438783fb0d4e0acc4a346978c223f2a348c611133e24f478f8d4e84c309b4130468b84fa014c45d81a3053a1844154893d12961ef43dc85091d16267c4ab8713070a251213ec27d117519e609287668cab17cc2f584190ca315b42ea427d821e2fc4328827d02a6252430782c5059613d420f81a3073e10cc387893d129e2cf449f427d82a6194413e8948894f00cc08444a5898e13aa13ec60f0bd612940d78d3b053a043c27a890d04fa0b1c49e893f0216103432a427d921a0b54156894f0346107c307840f127a24c43db87bb1d62053c16f810b0aee1c4c38780fd0d3e1d1c390827f04fa162c2c7859103a6129c34d4677837a070414a414f832e3ac438987110c9e39440a781208ca3043c2f584a50abe2fc22bcc4c709d9157e1548d3a8a27144448c44a59832043e0878fc688fb003c00c809287d70ed451843858e8e3b542b18dce84c31ef43dc8454821f043c4a441cb83b60a6c5c9826d0fa9043e0e5810f04c214541cc88c084c322fc737852884bf398429441cb8c2a043c28a83850702072c293839912b625a44a98bb30cf21d3a0e5c385021e0e0413081a3168e1c4c3a3838512aa043c1c08515045a13d412f81a3168e1c4c3a3869f0dfa1c3c30a83811cea107c6fc81cb05be1a8c2bb8bb314ba191c6e783e30e42129c77d80dd0a8a19dc39686971c0a15aa1c0cfa1165509862948962839737ac6fc82a30395097e05b847d04bd05be08586510d4605bc5d9425f8c2a097c4a889330d1619445d9867115d5072e0d18615083e37ac1308df90aee072c1cc82df02162d1c3518e750e261c3c0da8675008a008c3a386df0e4223ac1c08059176616242a184c30ee218c425384a50e390e160ed810f00a60e14790873d047e2f640f88e7101950e160ed810f0a1e17e45ec8e37019d0c6673880ce83af0704185855f08a9043e4a4851510be3c9c2f582eb045a13d420f8615021e25c4465896912b204340d182df0af210cc389870f0dfa1a7c39083e107c60ea418c8317070a219c0eb8d3b053a3d921c2c41f0be613d404d8b1b0c5a0cd41f5812507f625d2087c6150a2a217c79385eb05d608b427a810f016e34ec12f829d0d2218dc45d81a312aa200473a802300b2010c02380450709043e30a851510be3c9c116810f0a26216a087c41f0be613d446088bd1086230c16f810f0aee069c04d843316361c4c38783350dfa1c8431683e107d604941d483fb1189144e30a851510be3c9c0d184330e261d1c2898fcd1279144e0d1861508661c4c3a38f270a1e144c1168053053a24f42bb86a30b1219d43de87b90ac63b5422a4f2785523c9c7e4c1db0e79217e42f8965073a3934431485f87320e94726885e90b7183c0d184330e261c3c3a386df10b63f247e6c2a31f971a8c78fcf1f17653f2614e894311d63a7a42dc85b11d6254a3e5c7c90f96115276ac579021e17cc2fc86fd0d3e3b527e3c50b12953f060df81bd17253b561f08ed5075209942b04fad8aea162a7adc50b0a1e014c276493990ce094449c4935926a218a2a5cfad0a9526567ad824d13293eee12688789f6b02d40c94db1874236c27d9c07504153ec669d82a912ed1b8609886e106f13eb610f8d51042234a246ac8d504960e4c47948d5872623524bbc0cf12ee3e6c00380111f5306ac0494751854a1d427cece4306653e6e06980a512ed3e5646b824b11ed3df61de83fa99f71644258c1d30d35014e0298509096233ec23c84771edf0ccc7b0ce9103e933ee258853698bb084462e4c8399f6320a7adc89310df092c4374845908a092c4254ee7882e3b9a6f0c8b904a222fa49ac95f04a224d26d8c85f0726218a603cc070b112cf62bb82dc92af184421941e582a636c449e405380a623a44ab81e51679354e08783e0967b2cf412d8053108d2cf602988ba82df2cf473a40539aa63d5c6a9895705d6014c23c846d08ae14540b78cfd01c207e20b7c515045a37846a9805308f211b40b7888104b625220b7c1530c1e05bc12d8c9910f60e6474f416f933e05bc6a74dcb874a372a6f0cd531bc23d5e60c89971295306660c8edf849e096c4354de180a6) (ReplayFast.packedGroup 6 0x8e41c2812700a614242f985f9096e0c6406781f503f23dbc23e81bd1bbe3a2c2b683bf0ac116662e9854a8b2f06fc0e088191a02202227ac2a50e7908e611c810f09ea0934423443b881e3d8c21d86ad0442196435944f581c208e446744b1908a093412b88d288773d8c158c7550b7908e6070810f029a08e4158825713110ac611c80e110d508e6087814d04963eea0e9c1d310e6095c4cc41d3849a092c44b414d82a6049e09385eb035e074c070862c824f043c3b8824d1102074c2848127059616c40878771049a13d420f81a30c2208e416388531e961dcc3bb887b10ee21d40fe812b0216053211cc5090596043c12685eb09ea17e416382a905f205ec14b829910f6214c43b826503a202840fe812b04723c9415841d3824e043c3b8813301c2014c36e89d7058e17ac69d829d059616c417085f309ea17e420f81a30c22245c3fe87ff0ff61fe44d9855f03fa04ac4d58577021605344e185130ada074c34e89d083a7107c2cd87a0829b15dc17080a115ba1a243a6872504722ecc2c485970b32074c22d843a824f05340708771024e12c42f581af0c5b014c38584b70c5a033a258c10f049a22020a6c1270266275a093c1270ee204cc07080530d3605320a7c3931dd1053617085eb0dba245c162855f13be18440d1841f09ea26cc4d585950aee1c84387840b1d61049e0a38611021e1dc4170813301c2014c2f985eb024e06bc69d829d05aa053c2828509055212c433c89c7135e028408586a713aa050c1da83fb1c9613c40748349029a320a353c403025a1d9a33cc611028e0b5408781a3081e3ac4389870f0e221a7c36f8e510e5e19e4353812515da01f461946a78be61a0c16182650d4e323c4d346a784ca389c64789a907f60cd41c989e08cf3103c308814b04423d02258c5f30a1212c428286791d1512c617081bf03821f9440284b10fdd19e617080190036201c3f387f1041609cc258c40f0216028433c82c2829f051c2f582d5055a34ec14e86110346107c17084f50ffa1fe44ef840f0abe3ac40a789ab0e261c3c07e857702161a7c3a387210b1232ac52e858f0b2215942584127828e043c126813301c2014c2fc8997024e0a747a586770ef20b543eb8e8a824f142430881a3083e043c126805309ea221c3ba877910f61dcc3bb840f1d160284758853f0e261c3c3a386a71ec621dc3eb88750aee049c5d947d78bd617e4154826d05f205ec14b477181c226343b882cb01c2244c07081330ee218440d1810f058e263c284898b130e04ac1c98e448f83336c10a8ce08ee30384099898f070b141402983848dbb265c08741338266054a0b7c4d1041104ce070810f1e02043c127898d0bd6306469d829d021e096c127855f130a0e7c0b740e18a160384099890702661f04070810f04b223da36cc7010d7519565048257114d04ce3eb87711f8204cc08782590f82038428a8053103e27f473c8f5b1ee61954391891d07fa104c0cb8a05025a0cdc2708395010a054436e8376826720043b88053021e03843e0825903563f0405385150be6282c40f89fd141a183c73c84df072a0fac5028593080a0cdc065851513fa109440f81ab1f82029c27a807d0112021c09989e705be15dc39086d906ed200616b87c18f821f5e070850b13ad1f2e10f821d19011f06726877181c2043c12d88808d3b104c1da8f3d0ac114f615182a513d1075e01a853c81c3142c0eb88e901c2054a0e5cc891eb103863b881d701c21a74285850f0a2a014c2fc81cb019e378c1558e7103f207c425181d115b230da0ebc1d702a51efe10f821119c5075e087825903ae1dc4470468b89462eca0ebc1d70c2a043c12c80e1014e1a74285851503461dc43458527073227941518bb301a61d340bc81ab0e2e3ac41fe8e3912351a2e3b881d711be043c12c81d70ee21a2a0b7c1a312ae1c4c3a3861502dd0fae20a83ea8d170aac34589a48ee33934070470b8bd6157a0ebc0e10d3a143c2fc81cb814e034c067817b039503860a981d701c2142c28a810f0be617ac27a86110e161dc442788ed11fe095c2bb88f905f205e40d688b700fe09f458d814b0e260cd448286fd07f60ea46a989028ee31c2c0eb80e1021e142c28a8c99135633f4345470b83ae142c0878f271d4d1afe151868a83af075c087850b1932075c3b8810e83af043c7938e5c81c3054c3df870b053a1a742858515021e038462d86bf0c22142c28a822d09ea095c0d38be318ae255c38981d71dc903863df850b11061efc385850b0a2a33f40d382eb0c220a74285851512ae1c4c3a389ab0aee2ecc2c4845b01c11efe087870b053a1dc612d85150ee20e6443d477184b608b474f470b9e4e043c72e850b1d4e043a35fc89519f214a234ec69d00a63f0473c8019001e029c0698fa9019d1a8e4ab85750e151a76285810f00a61a7473c810f0a161ffc12d87788d3b1fec12d87748d2306fc0de81c11e8d18b67388f9a8a5f274c0fc4517837a06ec0f842b3896e07e213ec1a7073610ca12fc449089a145a093c58908b615dc08582e10c0e065c34e862d0e4232ac52e812719f5043e13e8691021e232446588c7117e1424460839304bd043e0a9810f129106562098e38821f0acc3518691032a39844a086bf0a5e043c02985eb096e0c644bb452f832a1a4435182b31cc2250435f85070a12))) (q (ReplayFast.packedGroup 6 0x23bc5634ad9816e2f7a563c3ad17692a162418a85177e11b45e2836917712a162418bb906d22f1423c8afb150a2d92375c0330dd52a16212841f0a4e295c52ec0c5074e1bbc3378338941f149c5b24483941e29742414a7986ca3092241c48306ca0d8c612448388f20d8c587803114f2120c5bc470980622f5c7788a7313ea1b4c5aa866f0e122de252ec367150a0ebc22b8a5d1576009c1b28a4708f229ba52eca85158e10fc52e8479161223bc1a78b0294bb0ff421f8365069e2972563ca7d08f20d9455a4a8588ae2bda0b0c1611dfd283e1d7836508ae283c0188abb06c62a12507ca0f185a11e458a4a8586ce0d3c5424abb861e39f41d64a85887e29742368aaf18422fcc4778c1494bb309455a8bf711de305a507c46d08e62c621d6c5450842108c1d646cb8a4a2d921d7c6cb15ce10842118a0f179600bc1b3836306ca0d3c55d8c29186a2fec26588ef1836037c1d786f50d8a0c3c2358f8d163d283e1988c310d962b9c1df8c1b141e1b3c37a8a5c94e710942118f8a94bb108421180df075d283e211832b14e60c8c5f046cb8d960f445e546eb82be3b12365c36706c60d3c55d8c291f222fea334c3a70dd619a2224c1e7089209c201ec03d0d9519765a38f1507c512ce05084b281b70e941ce89c081b3036c06c80dd0cb926f60b789bd0cf528360d78eec84ff15cc2fc827f03a2091a502c0531bcd27fe0068017011d27be61c81e693db113c22184f093cb0afc7a149a98a1637ec4d48242938f1564138455b888215fa2abc55b0aae180a4d7caf301d202ac12249ab8c3e3c2a4d4c0ab0419269e2a8854f0c0526960cc807f02a1267e2d182c2933304140838e8e931312dc752498584ba217a4bbc615034e0e942194975854a38b22cfc5d302cd017e30d859f0c06168471e405d80be000402e497188ce1c342a38e9492d7126c3014969837a09224b3c1a511d50bc60d282f0896714044f084b3046d256e5ec894a915b22b412b897e92b3258c5998a0e92af17cc2f3853492ab17cc2f384ad0a69216e0d4885a92a70ff4217495193b22784259c6e50d1112b625684b31c9d23fe23580df1f01198e23486628e0b03bc382488584aa22123b1c24f0ec523d664188fe919f134447a489788d6233a3bbc4d9112d1cbe30887768c1f183c39749398546323a1f5c5a507d524d62d08ee686fb10941be4933873a3aea490cd611ab60dcc65049199c7e24641b2836d06a632ea48ec3531b21246e1b183511ac923fe64288ed1a8e085c656421b843623fc66882171a51246648c835506ce36ca48cccc1069e332a488c46d09d9243e1ab8cc4920b0dac1b88d6691ff086c6a846978d2e0a62216c61508592396472885e91f718545c7843091eb12645b6421b8436086477a421b991a086c67f416d88be011c0b648ed990a08646a348eb9db2239675f852a91c711dc2bc48db809638aa21bc4371509235606f8e8491a711a46c648cf88c6117469648cb88be11942358dbe9193382c234846b1add200e0058802918b15142b548c398ce313410c8c589183360c10c8d42917b143471e873c82db00940b648b5805e3872459c4650391225e2318d22911b011c0228d3890eb3bbc10f8874910f0e4c4f6487599a2087477742239a12088c653487386a60d946b2462d9a820864683419b833618b239ccf3913c11a6e30b84e10e7118b634d862c90d7003400b809290bf185c179452b8c2e14aa42dcedb1c5910b675b842c90a306a430c8edc8e7314ac39c86bd05e1066e34d81a1033622d2424c39f1de5211623a856890030d6c6ce46af8c222e6435747598826175207ace7701ea1d641ba83711b65194620986508563012c0ec4225856208923bbc6130eed1ff60fc828703e91fe60d389568fcf0e7c44a410f8c0217fc0878e9d03cd1a8e30886a28df7054c43c82a5108d0a862bb82a10df51f5e3eb8849054a0a8c44447d7912e214414f888c8f431c5c13e479d8f1a094c3bf479b8a4e2b62328c5f30bd619423bbc607141913a623a84e88ee714946ed477187820fda3b3ce391c791d5624b83288e8b1d14293852118ed1d1663a852518f11cf6054838a8e5f18443098a088e170e5449046fb8c261d1236ec0470ec91ace47682a111f119363268b3e839b184c0e6410f80a2043a34dc1a90d351a7650482ef13dd1a6e0ce81a311651a5e0bd8e3a8d0733c467b835919d919e63f68153054a1e6233ac17b0d2d18b647b8197123916664ff839f072a27f2267c56f0e45043e30085f30bfe17ac0874385899e0d2215cc9b913ae094c4c6406f80de01b40c940c18c0217fc11e823f0181092e30085ff02de3ecc707423981e60ae4137412798ba314a092c0770325043e24e81e681c30494087812701c20656467824f11d1049608780e1024e18b433a85050a1208e402985f3070a3e5446a812503560c6434180cf0b32392c77388e31ece2392092c10f0a122354308805304961e743cd88d311e622cc745819d010a1034218870f0e221b7c72883790df623d409281948497092c467467591b6092c47d462d8bd6014c0708675047105360bc8f1c8267133c7254127824e043c09980e1029a2d022cdc50509e1049e0a98385024e08e416581ab0a12014c25b8319019e034c0fa81f91ede02240c2818b037a377c1828f6b1d1604141dc80f8824f) (q (ReplayFast.packedGroup 6 0xc7c5fa8269063f2d5c1088b7a84d309a47e28aaa84d330ac1c3831d063e01c41ea8b9107d61a4c13482ad07690fae01684691c2d0f5603882b7076b3f3c1a0438795c22dec10e8386875f11a452688c4870f2aac038835380662e6a1a0cc27043e2dea18ec0df01ba0c7218fc5470a8a0c765c88f8518250b4e06f82d18a8a0eca0ffc1ff038d05d630f853482a325dc718898482833a2c29d413d833a394a00fc01f063901ae0a0813c803f007c0358151079e0f2c16984750b8e15c20a8c41f02a210842118a1c82a301ac2f3801f0aa605447b68a31003e15b422683cf05a613a430f82d082a30f2c00f406b803e1084211841f143a20e441b815100d6288c2b685a10ade144c795834308aa0c7c20f8423003e01ac5118421143a05442d0816b830a1dc2035c423083e05ac50f85b102a2108450e801f07462274054834100d60f140ba4341883e108c0a8816b06a6287c26e83410b6220dc41c8421143a007c20e8343070e13a41698a3d08f6269c22a4353883e108c50f83a3113a02a426e85b10842287400f873d071e0d0c2f984e905a630941e28411146224921a0c41f084614441d1889d064a098a0b5c41f0846108450e801f02d62494284835307d616c42b84171874e11541a183f882d7007c2d88509028e0ed41a9857082a3007c20f8423084228742098415075e14241da892514460f541fe88370ac6177c0b8816b0bb616ec3ad86591eea054444e836706da0d545668e11178a2eac2498340876b108c20f8421143a10742a789a71c520b8c16843af8846107c2108a1d082a24942098a23003e0ff42b185df0bb6287c26e83a30b7222743ad865902e205ac4be43ad865e38421a9c47508de14ca169c3ad14f22ee20bac67b02ea0d4c28484a505a50eb61b1836917890d06184847506810d4e00f847508f605d4169cbf7069e2f120bac35306ca2eaa09ec13d003901ae1f983f50be63ca202fc1431e19007e035801f05a60ebc21284210846107c41c8a1d142620dc02f85f30a260ed40ba83fb030a0e2a02fc423083e28844808425142601ac00f867b02fa017a1d3c5a50b5211520bcc5090cf501ae18e8421083e108c50e8343106e01ac184801f05a62404510805f02f205f471c851308aa0c7e192838e80bf108c20f805f14063bb444e83a31e12287a02fc5e302d6176c211841f054a162c02f874f0d7a0bcc0628eed11390c762128423083e284a131c0a9071d01ae00f83af0cd20fc41d384b7075e007c33483f1074e0cc40358bb506ca38cc60b406b875e007c33483f102ea0e9c198806b04c60c72035cba500d6296a18ec42508460c7418f84350002011c55d8a56874f30540ba8bdb084a108c5368047075a1b3418f417586560cbc5368bbf182a01ae01384671575017e2f1816b02ea176c701401f8946007c28f84d90846107c29b8a1e803f007c035805e8683132c22a406b875e01ac19583c9077e2f5c6088a7304c71b341d6406b875e10942108423083e0ff419583bf14262874778836b1eda27dc03583ad0df21bcc337869514e6297454c83391f1a2bfa035c423083e267455289f516a607f44b6405f803e017c379869514e622ca02fc3af075a0efc60b401f80d6007c1d7845b00be2aec0138a6e80bf0d8c60b83bd1849007e1d782d306ce0d8c1a786cb003e2fb4131805f084a107c2e98bdf09de02dc28c83a680bf116c37386e90de21b0c1d6830f005e0d0200fc45b083a0c242658f931c9613b427885090c36120c006801f006a00cc55d80f700be1b544778557161e115424d87088dab104c60846cb953a2e5455444c58dee1cfa241cec500e6392c340808e8683132c5f483c315ad01ae1698bc500d62a541aa836b17562e545dc406b89460b4c24184ed09e2186c0358e11084a108420f8e4b126a285a035c5190946109420f8091016e0e9c37386ef0daa19bc75489f5169a01ac5d58ec5006a295c19c8afa80d71094210806b098a0d02241c4250842107c25c84cb099a2eac5a6806b06821b5c3748483012202dc50744838cd22eac49a84828cd31084211841f1439120e212841f09de14641d38351016e2f7c5dc4457888e13b2169c2d308fe115c2418a410cd21cd4578845708fe29043348a470672290428f83530d9600dc212841f0cca19b431286ed14e60e9c05b8a5106562f3a528c07314c5291e1b48b788e6b0b4c241845708fe290452886698a3e109420f8669148e031439a83a68cd3147c10f8669038a19943128a7314bb0cac52d4669884a107c062866915a9290623b847f084a107c58c8b830a4e297453748b386562f72365c47708fe1b2c58c836d14f91cd6373862514e60cac57f46cb88ee1b2c55a8a41004a22cc332862514e60cac54c46cb88ee2b1c1b68b8289070b4c2388483155e11c423b836d1859120e169847108ee30b4241836902ca3082241c2d3006e11fc2388b1508ee30b41d78425083e2dfc292821f0906023405b83a70dde19bc39a8ae306d20f5c610448380e60d4c5f942d3887e0ebc212841f09062a141698bc506da0d4c54a8bab11de2ed41d686f30dd22b6436583a685a711b45df847915f60b4c54a8b65158f109420f85271bde02fc33442d3884a107c2e9816517be13bc05b8519074e1b9c3788ac716ca28142f3861f08360b4c0a18f7c941f283c1d34ac7887e) (ReplayFast.packedGroup 6 0x20ec19984a3073e0ffc70387110db604e441684fb066e2c6c09084d90f1d0486182839f06120c1c19984a3027220b419b8daf123204c4723807d008e048426d8b4882730c1c18483910e7a1f84252878682430ffc1bb8337105a0e441ac87ad0fc1042622e8adf0912399207fc00f107103f6070838881f710641ed400f8f32043409c801900360b6c3d3800f0fe61de43fb86110f021a9a00dc4130861003e09c800f003604243d38575021a065c2ee87f70c8e18443b482db003216c417d83590fe2193c09080fb0d5e1a8c07f80fd0826151422d87f30ad6300c353464f853a19e4185c61d1a7504e600c879902720c2c2eec7f70bba0e843bc45dd8fee0c1c184873d0e7d0c2e00c84190fee03ee0868305061618440d186af1cea158c07d4139859619e2090c305061618440d18c070242158c32783db0e26254a00cc019100d023669f8d050432358200cc0190fda19e40a9879903421d4435d87170fee3a342008c230fe604e43d340198f7a110c00785dd1be2006422782eb011a082c221800f09e2024c47a45dd8886003c6f88019089e0bac046820b08a615c43aa89ed0bb91d56182830b02ca1d523e3c0a70b7104e620a81388f5b18fc3c3478f873213ec47d42db85b60b8404687de805706cc015806513211e0604d87810fe20e443ef478b8c161a9a3c0c09901421de41ac87f0856312341584771860a0c1c25b83328e7f0e4c3f8472b844201f423ec4d911d90d6618383090e7904c618283070612370c6d683591b8d0236098808d0fda11f47124131811a1fb422984430032113c182830b05962734162820d0ae23b4439f83da811b04c4046872b0f4e1de43ff83910fe20e74221844f0596201c3de84eb04b6137c6c1472b8f4e187c221844f035a0b2c162872b14211d0e0be8a9a811b04c404687bd0e86187c221844f096e3ae23a1c779028e0064007808b0886113c275807f0ffe096c65684df100d1c1e0a3841a811b04c404681470032003c04587428caf195c383474388860064227800f058e174c1068df10bbb23d43de408d82621774046473f8886113c18283090e7d1cae278872a8e7f057c27580f48bbb0b2c2ee472b9d3607b44d445dd88860064227800f011e13c439541fb86b23722046c1310032003c04681fa88630c241858b8a83f70c1418480f50886113c4d584ec8263207c3c08391102a0e5c184830b034e07ec1fe81311036017c405873f1056182c21887111ca217740408ec88e7f0c2c18481311036017c4058acb0f5a209c30880850f8d177620a87ac82630e4440a833703f60ff43c081a7072e026c39f84310e1e1c4436f87030db60e0c09887c71bd21774405882b0e860b243d6473f8c22209a0fdc7810e7e0064007808f072220541cb830903f6206c1ff8337198e020c3e341fb86120c2c02f81391e6a0fcc40587ad030a168475a882b03f637f23aac15f07b51cfe41187810e7e096c3e3473f8f020e4440a8823073a0c14184881f0c2a24cc26c8e4887231454183830901660e4239ac509071104e609c8f348e570c1418480f48e133c3c2df89d8885b0e7c26e842c827b17a469d408582561034042813c841f135415f820e8def131c26486028de7042c1518f308ddf01bc7da46ed84860b1c03a45f58a1617d2374c4c7099a3b5a36ac865174225e21c2cf33070a1b52373c43f17911b8e4f282f70c051b5e1ac8d9c8dab03a412146cd9196225c69084591a3d1b2e0be82448d7b275c1d088828d43346410f8da48cd325644568b331bb1197e79980e880eb133403a4659872e27f2329c53701c213c42fac61b0a75178e51a80928bbf17a42fc853a80eb3f3c1048075048d048e08681231ee1176e28487548b8f029c12345bb9e7225da1f0c575021a0e7427d809b07061b8c1f045b983b6091a2d4c207015a26f22d2c2e505c62a022cfc40b1ce5162e0428a7a8aa7151406f8ac28a571384295454f8c9a2422299c48d00b2268c7a4452d85be042c32f409f813e241c1ca88fc813f0e4c04f451f849a026406344e988ba2d22092c20700ea0492252c25509fa18544bb83a50a59124e0cc865289071434131447b86d60da4660434b89960d2a21ac6a103251096228844509e10fee1fd8cb1196a0d3c65943fb87f6364c1aa8d9087f70d9c400434186ca0d021f5c1bf12d10e1e7458534842b0fac5e18b63070e088410a8a7715250e1e5b183eb17860e1c1728e8116762ea41b08a9287d72d8c5928b4b07d608440c38af887d72d8c5928387870e0f520c3c2e502fe061c1718f11059e0b347c6859e87ab0ba44984387864e08bc5a54341861a1d7c1b3836319a90c760d081a5109909a6535826916220f5406a802306820c741ee8041180a17fc0c885ed0302109c2148b7b0a76034c29380c511321e2c3c78059114618c431c86230e560cf43f1838717dd0f566028269162206440c685ed030217ec5bd80d303d607bc53580c5173e0a6417c87d6876b06dc0318622863f06d446d4269863e0f7422f8269180a149c5bd431f863e0cc45dd426984d20104254872b0cde2b54535431f88520c7c21385f51cb22fba18fc31f14d50e1e73f8c26863f0c7c615846915560d040158269038e19b431b805901762dea18fcaab063e2fbc1aa8c04868310a402280471f850c7e73f8c2706e60f3c5dd42698682))))) (q (q (q (ReplayFast.packedGroup 6 0x20c3e84169957e09e4155414386b21f4a09cc1a7018d02063ba8081072e1fba040c0b3027202040d482550b7621440d4813902d208d47668081016618540a187371e7e0d741b0863e846b02cc419881305960b1c3e487af092620320d4c1690272020405987850f2606a43bf82cb058e1db43b7877d033a093c0fe89d90d121c5c5a341a98f0a0204059813909fa094c1c88235035223ac35d86e506ba27820b4c77502720204059825509fa069c21641438e2e25da040c081028604e43ba80b304aa13f440287eb09ba259a040c143010204e405988410f660b143aa87d0828702040a182cb0f65050e0598775013204e412a84fd037606fc0a1881312ce089c39587c8828702cc3ba80990272095404084fd02d2050c3d541698b6202cc04c813904aa13f43b181438c2e259c11382f10d761b941b08ecc81031dd409c8143033202cc04c82550102031c31d86850b1a39a20a1c0b3027205a4120809902861f6c16387c50102089a0a1c13902d209040cc80b30132050c03f851f044e18ec36f82ad10660de441f42ad858e1faa120c1470a3202cc0dd8017037e00343c982c701161dbc26d877f08fa2ba20b4c7750166221409cc0b30eea026409c8169055a110c12087a30f5618644e24241834e02cc1208433049a01fc28f84f30e2a1ae418d8235105220242d18596848302cc20182410f8a09447674443905e1f44407881d0286176441e42ad8eea04e40b480b3055a1f4440787b300fe050c16381990a3e20f4420863d025a110c72889a4855b005c0b4800d011602cc3ba8139037606fc0d382ad0f461ea41268143058e1ec43da847d16450ab60d380b3055a10cc126807f0a3e13cc38a831b0a0220342c687088a03050c163883e88671f0c0a187ce855b1ee4120c1a7016601fc32b851e827305a40dd8017037e003404581390482084c3b7424181660b8404c824d0f461f4409587d90f2a184459487cc827304e40b480b30eda1e143c4876f033a04ac0fe89d90d121a1c38b86a91d7a175c219413982d202cc09c882f0fa21ecc0fe819900fe27642df851e8273005c0b4800d01160ab405981390f4a16343dc807f0e1104e605981bf0f5e04e43e441698166090428082c5059605a43c987db102220cc42081fd01061c220b4c501058a09040b487f5058a1fa40d385950b163ba43e4458b81661dc4344858b13b11dc630587a082d302cc3c287890ede1df4305859503fa276434486870e2e1aa475e81690865140612085010f1221443bf4501816614043b18851108220bc164880f0fa207f44a889d9066a1a1c49a86a9140220f23b1c0b3102620a416488090f8a07f44a889d9066a1a1c49a86a914022062280c0b30fea107c305876b10260abc28087628ed7102c7674241816609043ba82510fd51d8e05982e1102e20942ba8e410ff109063fd80b3035a0b14165861f05f20aa43dc824d0f0a1e4c3c4876b0f221dec05085010c16068c12047558ec6203a394c75502cd135e03d84d70415176604d8257034a020c4e28337018e1764760863a8d3713ec12c869a8d6b02c400e46618c1a138c35a4101808e03143948fa480030004001810086431984190449781be0eca160c3a705820512200c9eb05422862098c59308021c843878130885b102c2164171892e25aa007c00f02e10e9e00783a6870f003c1c3406b801e01aa0a0c00f02811da600789548eb3003c4cc4755801e3baa256c00f0959144e00785128ea7003c517448f801e123a3a8c00f1ee51cfe0078f6a8e37003c7494711801e3a2a36dc00f0ea51a760078e4e8d23003c6f643b7801e0eda00ec00f0039115600784548427084c1088c9a842733fc1098c8c8b431684649421d843a087c66045a1843a087c66c426b8be614ea125c5a10eb105460d4815081830304125413b827609aa18ec1a906391a2e0d289848cf301c44f2401f803e2dca327c00f045a02cc747462b85be387a29ec53d0d39177645e82628497134412541cd854a073221dc60b0875126627d8c9c85df0b7c596410f8932043a14fc29f05dd16467598d3c8b1f2304684458d81661fa42c5c1fd0f71136e05984db04a2095441044db8f3a02ca229c0a90cf5113e3fd839f0fe9112e11a8e57046d110e225840f0885112e3d884010f65110e204883c86ef18ac19c42af8b1a164c2ca85968483381c389869f0e361c3c20f82df0aee24e429687e9055e1c82059c7dd0fea09047e0837701660e6c218878c84831f747bc85f90d221f943ee87f508861fac7bc81bf037a09040be85eb1c1206ec17c829d0ff61e5c0a986151c0e1c4c0fa87470d15110e3fa81bb037a14a414e81f0816702cc0de81bf1c1220c2218c1bd037e38221f5c99f05990eae407814310790dde3ee80b307560ddc3c443ab8fba02cc1d2839d105d0e4656d8ecf06ef0e643c240b3816614541f5435988a2111427681bb037e27fc47a43058b2a398a0a1c143060909ae13582c2863f18445d9431788d6117468643098612246c6bc834f1ad10c266ba8d7f06ae359a183c48d063d0c160e081bf0b5a0b0a17dc467061d0b6e30c885a827301fc0fe8c968263182c75841218b22163c38f40ff825a101c2c5401b862e0eac715400f801e054a00cc1a31ce9003e07f8611001e006400d84530886113c182844b060e1e7c41a81a30ee2) (q (ReplayFast.packedGroup 6 0xc9c073828f0312115220dc41b074e3df223ec2a50b31110e0e8832700c21a4408c443988f2109a21ac08f16d2024a219c6e904a110b60e8889f03f2076c14e8f7b111510a623b84f0884f1ba42764425806e023a20ec0371685100e25b8522880310f4223865287db0a0424f43e788da2c5a1eec0d503cd0ede037808e876703ac00e43b1880227f2111c8750446360a1d5c06b07ed0e5e2f485f90a710dfe32686b30a9d08666858d45043236220e5c1cb06fd0e462348ae486ff32246b042178a96163a109cf0300fa084c68482171a850df6073827286f327444e78399137d0dde1d383f886b337747708a8c869b11b47bf434982063c6a18dcca31ace0d546b243019c920bc64398d7b069e35b2168c73906350abe08880f8854310541db42998abe0aa40f88a3b0bd239c434b42499c0e38c44ba40d983560362028c64f04910136028804d00c101fe2a2807e84d3119c7514235891628fa0fec70d1cda0bea0d4c6110d1e3804379417186920d1c26983f6804300840b841938042271a0c8c0210e95063601086ee8313008437b418180421b8a0a4c02108690496010812480df0084037412d8042155a091c021134d046601089ee8207008450340f18042297a073c0210ab103660108f1281ab008424e40cd8042039a032c0210c0501860108192808300842ab80f0805721247a74021808200ac010806115f90086020802b1492035453f810307ba0cbc580804701b22b0417e8021146606a41348191030210a41e583bd16422c2c23381fd05f6037c46a88b50d821b2436283b502321bc4325872d15de01fc1d98e0d118a30bc09685930c0e2c1458380cd00ca0df405e87830c45040e06c8ac1061a0084081402b8ce606a4134802b02460f340c4412386620364569402b824600940d980d5008206a413484270852063472d8061152e2eb4180806507960ef45e68bb708d2037c01583dd02920dda015c429084e396c5d68301065e2e9c0238fbf005506360d48269084e0f2c1e483bd152e2f1c5e68d23176e3abc11a80df0cd62cc439683ec824706a4134812307922962091c0d514860d6c1b98a611cfe29c2081c1a904d2109c57e845d07960ef43ab8b2116161b2436281fd01be192c396856b06fe040a06cc1a9079a09a206ac1a904d206440c080d317bd01263138a54808301040d483bd04d101060208049173a06a4134842705e201040248ba30a8a0f245cb8467079a0abc17d86c50e5a15ac2d8834d159d032e23386b08097151c13d82670e4e2c9a024c0410bda060417c81a904d20ef41e482f1008206342fd815311be0a640f583dd01aa161c53a8bcd183a037c5974041835209a41e581ef01aa07a402480cb01b20f7422e802f00820d6453a80cb03de0f7422e81e90092035406c802f00820d6414e81a904d20ef4533854501be1174017804106b20c3c0258e85116a1b0436486f10c9601fc7068197024503661ee845d005e0bf40da8041053a06a4134841d14a628dc0a482f117120bec5a486c10d921b1436186710de2192c31c872d0c4e26d455f805b095612a427e80990aee046408b858301b2188c08183bd02522dd471188c50b260b42065c06116ce06442ff81e9048e07bc02483dd0bda032c7c685350542263c1178b4f066f253421f8e7081972d9c52c819103de0604213842901962a5c1bc80bb1cb621fc43d833717590de652c8a9707ba17fc0c885ed0302032c5b3853505423e8a1a6c0df0d92192c38381028213119c74b406183520f24134404b809606d406f804105fe109c2148adf02121b0451f84b90de2188c24b8061067e0d34530412f825e0bba14fc475053d0d6651f8756868b02ec42b42f183520f2c13442af855e00bc0138a44855f2b4c0118a5885432f1c2908b66853f13342e784ea848311a47dc41fd8a8a151c5858f8515e906de226844109d906a60d481fd036e0a7a10dca13072a287a0fec357036e0d445d841b7866206a40db835106ae2ec40d481b703fa0d4453241fd879e10e41ee821b035206dc1af8351077e2a8c6078c0107ce037c16886f90cde0ce47c68b06835339fc0d441b7853e07f45f38241099a2d440db84b907ba0104530832b079e0f441df8bd117fa06245f582ff08b61514011871f0d2a189c3198fa6848309040fe825188ee13b2120c2411c3505260228047029109061208429084e09441a28331053f2eb41b18be684830d5c1a885ff0bda0902128c5ff0bda09441a88357048309045d842518436132c5f38363175a17fc2f68241866214ea11ac5450a8e2edc7c28b8c843706a40fec1fd06d20d745f341fd97f20d4460541a9884e10a472c81a906d20dd455141a9956e0dac605414383420a7c15081d1094607d2045c47f13a5020608e855280ff037c1d84017881610144e7400d8eea020400b81bf001a050c3dc880503521fac16382cb0b1a1e94045807f192d06a60d4861302a506a63dc80b301321fd41d089c4828702cc12687b881030204059877504a209543fd82410fd502063ba89ff010216c421280b3037e08d41d087d1035220742718c9f034a27740fe83aa810316c421280810286187c6ff41438b6210944ff81bb037e050c1d1821b0f7108d611a87c5103a0abc27181a70b3d08d6059860d145208d40d442ad86ea35b2120cf09010108d61d0876a8353) (ReplayFast.packedGroup 6 0x4dc0e9884507f61bec04184a881cf0b5c014813508f237c401e8401053a3e5c27884c70996095c0e984b10e5e068c199831504b619ec07383fd1c323ac438986fd1ee226da12dc333000e0ca209ac1f503f204d416082aa826b07e40fa8401001a00a41678f9704b611dc09a84f10402113409b8a8f05022a8212dc2cf03f207d407c802904d6120419985eb07da04dc26b84cd1f6619ec74841e781f200a47c681f503f20744193825b0c36170c16081e701aa05740ab811884b700a420080f905ae0b3c0ae8f8d03ea07e40e8832713ea09ac09b870507da01bc12d4257932a095c437440181f214dc067844902ae022401489f51f1a021c0d580f903ea07e40de81d1064e013400e81d1064e00a4135840102320aa4160813b059d1206240853a8933187c7528481940a166a224c0cf01f2079c070853502ea0fe630d82d683cf3c6c07c80291f1a07d40fc81d1064e079c30d85c305820f720f3c1f505ae3e5c21c81e684d7179c135406b936623a44ef89c300d6275a042c611010903e601480f905310af64c68987010a244a07cc0f9019d0a6676f8996829f264c4c6898b09be126207cc2bd01f20a641548439006a3eac368809107de2f7c04781ad02be01cc5588e7105f211042f383f9029d0a6607c82bd05c600a40d78449037600d47d58ab11ce2157c14c81e3087e17a42f3861d03c2253424082c5010e05940af86911cf6126e6ee83da8903315404982d500de1c141614449857a03e421cc2a903f103e615e82e3087200dc07c8ab103ea07e417a8481022903e624d815f010e0af41628439156200a401b8c55057a0b8c33a834903ea06f422480f889370af40d78439006e21ac401873f01a510e621c803509360af41718091011e06b4008811489370af421c83331ce210f47214481800e1b440264439805210b60fa849f06650b062e185cb05810e9e2f882bb05350e1606a8118861f174c07342c183a20c9c14480e100c9049e093821f189503e600e83bf01f103362e280cc847b307c0be823c857b00a4782423d9f66111c08c42218c8e2202101c04100c90776167826d026d05260a48152829f0eec1ed40b39006129a014c0290a163a9405980290bea0b3a073c17d030a3eba059c029029e38240ef8eb5030a142c11680b305d2077430d899f1d36039c38d41dd805214dc0ee8029029e38240ed81df1d6a061411680b308f208041618df100162a4413942018992169c22a41dd83f200a40a78a9f1c11053e01485f5005214dc0a78479163906464f384d31415053e014850b1d4a24da09ac477163904b67978e90823f068c425407b825a0f6a024c22d01660ba410182bf003a019407c83b90afd00a60148049007a01ec0fb81df0b220cca029c5ab08a90126014805303220b1409a8e811e4e0124712814f007a326408f4191829e07dc0148053047a06440ee8029029e00f40298f270092088464c8d9706ce36920eec02900a608f40c881d7029e00f47938049193232c465c83651969064671280350bc500861748021009d053e029802903d2038401e82e9048e02ac0c0814f09360cca0a7c0e1048e013c19941498402245a0a2c035168504061c2891880a73cec01480a70202014c1648b35026b154c73840538052014c01a80ce80a700a46f880cf00a6178a080cb6905ad03362e6806480d716540d1814e8093012401484791be2002403584ef0b9601ec07086cb05f101ee0f480e1048501ae24e82c71f9d012601484391e7501062be857b08a900a60fc81f50b1603840ee82f505ee3c9c03d822d01660ba42c78c83047600a40a382c503260124020831307921ca2020c54f03ea320c11d8c3b03be03840ee86cd043a009c18786c90cde00fc02083cb0b4207f41c88d130442321a024c155029100a603d858f18762c340fa855700920f3c1e885a110ea00a422d8527018a0404216404980f6155c2c5858f03ea320c11d8c3b161a077c07081dd05ea3c9c366821d004e012418786c90cde03342a7803f00820f2c2d08391187621d45c280c50859010617a82f71e4e0ba402081230afe060403285c10269010611680b305d20f6c240812d00823a0c1d3806b07f1033611680b305d20f4c0c883cd029203341e1848100120af40a282c11d020fca2c7c1f503be162c0708f270aae28d42c782c50b2e164412dc42506650126023875716921b0c12d80488b2f0ba40c085938ab21f522c7c557012116363df87c0822b0fbc047811500dd162e2ab8f3a86f3195412c83788ab7366c10f8d16843b08746454559889a15fa2abce4d126d154e21f87d48a9f1f2c63d822119c114f6483853d145514e62bf806480eb01d41214519899a1152275c015022910ce444825b13d10de612d889280f701ec275843301c213bc2e185d30a323acc1228185135e0fe410983790a72275c7b389c28a73096c28fc39f1101146623b8b1680f707e449b81f503b6077c03d413585ea04d4101816705a901ee0708333009e0ccc17482451d220e34797807b058e06042ad8fbc8287095c12c8143111514063cd8c4489d724dc07084eb1b5613ba275caa71dad136e2e185cb00c9134e15188f682ff05fc0c780d2897313c42ce84548957353465a407980f22bca254cd4d018a310c2c38c46893b11e47de4493892609644f944939096096c47c447f83a2))) (q (ReplayFast.packedGroup 6 0xdb61b683a10726223a1b6c659112506a623d8dbd06da32fa0c8c191035210d41f54395873e0e544e0443586e2243a219c38d1d2110c60ae815700c103ce0178ea081df03bc07944279ace10063398d0883cb25240f288ba87db002421b42ad87da328c1568d6887db0fb41b7837119590fb66c4837319510fae65e835f1b5d036e67e80db0a3d0f964eb839313850ee6152815286f30de426b43b1994e35d41af8d7e84070b9c101437f872628521bdc5a911e90de677880e886ef01942e3820e869f0e3c2fc85f30ac2144a1a4cd671ab236140fe8ce8863707f46814307887a115a10cc00904310bb61ca869a85871014330423d89c23a6211dc23b047907f601781fc81ff002407f42c188621da2127c55d049d0afe7e0800c81ab074406a40af815e0c6c6ba835b194d02d605a806084b309641b286d684b3367c1a78da48497096412542af86de35fa149c2970cee1a4203bc077037a0a4a0d4c1911b9233341ad8db4832306440d44299853232b47618ca685330a646b383731b050a661b683671ad9095e12b8d5c84b309641b183691b2d098668c84371b2509666d28d9306de368212bcd6106ca356a125cda91b2a0d946d040f381e6018209fc373150d03b600a813f01d9074e24f81f4835306a44d681d2820312dc080853703f23e34067410184ae074419381010c3e06bc0f481ed087202540a6826b0709040612b825903da3bdc067814d04d617d44fa8ddf05860b3412b825903da377c0a68ef7019e0744193867506920aac0de810104960ee40af82ae84b3095c0f68ef7019e09ac6ef82ab03b627d455e4257896e07d44b980ce849f0aec138424b810e022400e421f9292054c60688ba843b19d406c421184c2252206cc2d701b20b3a106c2db12f5081630982ec84030fac16b40d5864e03520d6c3bf0ea506a66da89ad197d06561e980f683230dac1a88363197506366538d6706e235fa050c0a108950206011808082470024091418185fe0c1a091c1231ad905f600488c2826b12442bf4123801218b2046c0090119040630d84e7028102be18d8367069e3292055c4690a9900fe23288d280130804004803f08da03840c8818d015607b41218075058e3ef2055c191031a0384055824502fa0be430e820109de00fa055c03f001208041f3407780820a5a035c46d09e1012603b8bc0807f00241988009020207bc091803f10ea08741e68340807f0024100806b031a04040f68f3303de048c25780e1048e02ac0c5824305d200fc43a8a1b026a3c9c0c080490ab20832024c10105ee0634793800903da12bc0708247015e062c1218bd5056e012209ac009040201ac0c68f33096a00341bc84931232183c74081430269048e0c680e1001204040f682470156090c17484af03223c9c0c081230b25050e10282b700820a6a09ac06b0012128c0a184330d1e06a43a687171c0e031444783991129048e035819503210406035818d03223c9c08082010012326409a832f06621a842ad8123018a011c01380590c66199c1b283e51a3506561628090832308040358f3a820300240c680e103d6091c0558191007a04020c8c00903d6053a0c6c20100d60a620a7c1f1147639c209acc4f043e31aa091cd97043e345203dc12300f5049e0d68a1081f309640f8406b819e01ac059c15f016501ae0678201032201ac66b806b032206bc0708009040203e47768bff095e11b40f685c700fa0534277886b058e174c1bb813480d708040c880e1001203e40f685c7035e128c09382cb058a0654776806b049e053a093c2010322038400480f903da171c15482f700fa0b8c09382d5095e063412581348293119c23587771a5d04d60a4824f0269063609185c10a71049e0c880f900120aa407081ed0b8e049c17b82e3095e12d40a6880310d60df4029c2c30b4e014a093c2f701c20b8c004867900e206044a680f10ab103e607c8e4d032103e60c8830b035e2844004851704ae07c424a80f9010e055c162808909de3e0c22182110152027c2a540f984ae064469d8605061606bc508807d01f23e0c0c684ef042103e60c8830b035e2844277819104ae07c40d78a111a7617a40d782e30012053433a891f04b20a5c15b80f9024e16342a5811d013d06360c682bf049e235c46e88d1033a3d7215fc18d049e22c215ec47313a5096624a811883230644004846d0402109c15e4209823a23fa0c8c0cf00120cc415e80e10b8e076c0f681eb03a228d476b820109462da421a819b00660cbc77880e90412027c350837f04b213840c888f309f61a32104c00909460afc350855b0b32082412c88490c321d8444342bf86fe09642cc8e4709c2047467b42bd84023c1212dc94d042d095e004824d88e639c2108c12701f204742c642098a7a0ec4292837b1b3d080625b800883cf364c2c38dba83a70d3c663418d916e23c446c89070876242a041c4d5010504de2d68d00822b186c29a40f981f235241088d1a81f3087c43640e782ba0452042c06f0125002607c80090a6d00a600884ea800f055c037818d000e023a004c0090802039c163802905960214126813582a6263430882bc810b22040a98853010a21da073c0f909320022041c2bf0411002607c800909ca04d423c865280130b3c014813508f237c4004867f007a079c200800d01ce3e5c27882010996) (q (ReplayFast.packedGroup 6 0xb2c0a38a83063a361467480ab1a11020e0428165011203640fa81bd0356034c0a6804d16d219d404182a905ee10b416283dd054216ba041c91f03a2040427782ab059e377c14484c7010604dc00b82190141024e62a8092818301c44cd4093812601c44cf408581820364042814d03ea172c2e180d5085a0b341558ddf133e076c4fa442d829a06bc72684b0810b03640fa814d02020214154828103b6080403884d701262a0c01b8300810b036404282aa8183030415482d68183036416b8085835e393433a8085006e10b2041c083018201920b6cd811a12318c0b68d7086b309240a9420d841a258a15dc1011ea1028654180a084a7094c4af40a1928224c44a589490142250a06cc0cf1f1a0362081c5270ee503b61ac83da81b3033c5588e71087a03b47ce8675029a0b5c06c8103015238d2076c0cf1ce210fc558803503d203b474387230b8e253433a82bb0cea05341ed84750592377479b447587b60804049807306b10aee0d782cb010903b60678e7108822ac401a81651d8a17342e2809318aa01b403880d3035e0b3410080ed05760384180444780120404448437789c6277a0c4c5cb060e0622105c0a3041608fc223844d0afe0dda194cf69065100ae0158ef281f303e40fc414b82a625244a3814b1219115e13782710016115a0a4c1491a45028627e80a08877371c63b8d2902da375a12fc25f04e50f96467806486fb1c2c496425f84be0df21cac4670a610c761ca83e4823f0c7408f4221863a08840cf88928333065c0cc40c38422030a18bc0211ded088618e811f11ed080e1b18d6c809f0c5c683845f1ad5008602783d90041062658b84ed0312014a0d3c0e10b72148a096c1db1e65008609682ab034e170c2e5804f004212d40f6820304420b641dbc5d30939088602781a70b96170c15582030ba60a741ed83a906820882101c00d01c2148c10184cd0485008609681a70ba6170c2e5804f066600841db82d909390ede15581a70ba6013c1ed83b70682109a1dbc479076e37c2010c0e10a462a7c010412d834e013c16382a905c604b423a843b03e904b60f481ed066604b42164305860a219a23dc0e10a460ba40324475896a10121dbc00b0b9606dc2bc84ed162e0eec2658935076e0b3221dc479080b0c1c0db85790afe136a182c0091b8225fa0d3c04f09dd047e0d3811e80ab33cc6c78db503fa3752027c04f09ce12dc18280e1080a01540fa84219ce2127202ac4b7060a0ccc02a85da880b174c027437d89a60df2182c04f0587186c7834159944e030e4a18931128e1b8449f404f896e13e419985eb0842136414e82ab009e07d42538e911bbe056406185e709ee005c28c8f2c81870ff41de840508ea109c21d83a101863ddc4ed8305058611ec4e7451989ae2af2027cf9708f207a473884f1009e132c0ac80ae89ef13dc6b4443b8876317a27cc983096e003477c8333028211e47b0415980123e7a019c0910066056218dc31b1a0e339c4fd8d56863719cc18d8d1089ef19cc6854421801a260c30f84b70666050423c842089ab054c45d8949188a24f223ac9411cd62522202c8791cd62202123c1b718110086010824687ff11d44c18570863719cc18d8cdc876f04dc1428e28802f005c1db423588ba08d200bc01707fe27521d9c3b3125624bc202892889a30f3c19944ad89a2228420288aa818b12b406284d489a3102c1ff88a488433a9428581d2880f18dc001805a860b2204473819f13b626e418289b0846b009c11a43b3881a101a181c0b11e3108ee0c2823a847f134411f41c183820eca0dfc1bf0a31006e181801a82631084098432185fe0c820a1c1bf028511fe0e0847e8457002411544e189ee13e438e439d8daa372c431839d12c9137e004893b10d209544c0405183b60142083c107020a0072110c15309c2088426f819f11cd031606280bf188114f619781f88a7322fc16d88c68a4b0e843f3451f90c609744bc45178012256a07fc61701fd13ae32f84d6847f08fc7d944e182a60f6c1d484df1372239c4e482f30db23d7a26fc2db11c2191c4db44a189420e7c1d088648943218c1d18978849322ec4a482491281078e14681f28083010422a8513095e078c19284a088230a9447440ef81de09ba203c411080d062617382850311093e3318d7c8473093c11c8384890f124c289867a87c715d4086848707c5135663280bd19510aee14282bb00c9126624c839f074222ba269c2e504dd131e17b8620880f101c51244b185c60aa408c81f4844321f4110884683a70aa40e944ad9afe333405d8c72895318442c4404f809e091a11ac2350ead10ce2198332816b013414380b4894f076c0fa449d893a3b1c6bf449d920a328c1b18ca68237046c55f449991560e8c5164493815a1ad2248c4371a490d2e1c780ad06950ede00b89da832709c412f819286830d0435e415982b20eda240c153129224f435f88ba88f704dc26b805e8103161c22d808081cf12b470a40118122023c00880e6888712dc0fb4373888611ec1b883731b5111ee65c836f196d115e2208df08897054c4dc82a511cd06660cc884c889315b42b784548887365c6ca83751961096612c8d97123a364a21dc67318990bb61768a18886b144c22943eb814e3eca13ac0ef04e90d061d1851e85e7217c179860f145506a63af83410351) (ReplayFast.packedGroup 6 0x2a4080823b03f204e404185c90dcd00be1958d72803705f410b80090152028c05b8353003600bc091830106ca0d8c1a38d0f19d6086423583f11b0e08245a4808d008a07b4699402f8662006e00180a903ea04e474884d08007000c19381d1003607d2001c03d0005006e1988003864e006c0178f8716be00c40348a8700062d742d28ac900963eac5c34031842a04ac017c6010bde006c251802f00fa169407b8f8d0a6a0ba41718a82805f17dc2f785fd05c600bc72a847a805f006c25186fe803700bc085803105d20b8c00d80f700fa3954201401b806200bc2fb85ef0bfa0b8c00d817f08f500be0858031042a2b24017813f150e01a407b8b3b16ba3eac0f78b45170e2d7c233869904ee293a09fc21502570d9c5b8410b806216940858a8702562e0425b821506e20d6c5bb8b6b0ba60d32095c2150062042c2d2813e821712dc2d28e5505d20b8c291403196fa002410a8031086e2c4a018c03100fa2df42fb82e50c02063c2f785fd05c6061c1668b350a6a11ea018cb7d00120c9c5568b3b16b208bc1ea4003864e122c10a8069032a18bc07b80310e3216943328ab9151619c413d8002808711842a3802303aa09a445a85b50b661b0402186c2813b00bc0ea4067806a3d52021c1fd0212065c3498b370256099c2a380dd037200bc17e809d056a130438e804303b2121431540438086019c311409d8aee0b7c08580dd037200bc17e86ab0d5a1aa434f874702ee1794544868f013a121428d84bb0466140a105c12b0b7a196c112875b076a010c0bb41d98a5a1d3c34741d5872a0bea001c1d5000607620fdc02d07223e04203866c83c7047402e41d38576040446640a186ca0282019c5a50065047e08f8220833306740cc41938202064a05ac2e70169073671682f28393074c0fc41318c1604c20dfc9570202003430d85d50ada0e1a024c505020201220dec46d099612dc27641ad86fa0e7c1c989228327064c174829f099a033c7c68017122207e20c9c9f5019d056623b80c9086903be23b8a68801f38e4007404f803614da003c4e509ce013c00384b70ca60eda027c31309ce12dc6f881f50626139c6f883cf077e013c30d84b7020200345d7814104d6177c2fa85610502377c17a8238800f001c027c6010585001e080809109ce139425b800d0586141c285850901c211240af815d0592001c7c6818b009e0564077828303c50566080800d0359013e0a3804f02b20c6a0b4c6c10ce205a20c0c389047e0e2a0b3c0cf026b3e3409a817f0273005c0fc41358b96033c0bf813481c704040714135826a005c0a74135820206dc36d81d1064e06f42478065026a11b40de8495091e06fc23f81eb0abe076c0808331019e05340598201150604a60a388c90635038e04f8599039a1664779884905d903262658250800b054c4a480051289024e1a58e5a80c7132425c405f80121d9202cc469004a072202bcab314aa2b4419183e117c901262148020803707bc0494013801a002c00983ef0e5100663ea804902cd001645d81a30c221eec3db8575021a064c4a58057073e381c10f865d0d5e2ce435180190e1e122422d8545008e008c06f86df0e06018c31886450e76016470688c5081e006c56883210da61b3c00286f50252125c19f8ee280370ea420f87b709f62c6c16e8335127e017c4a3833d0676006a031c0df0046122431286f109c21c745688497067602741c140578326252c7378057074a0e64031885880af064c4a58e6f11760a8c49e8f27126213f4170829d021a15d40d18611083e381c10f865d0e1e1c541d486850e4213cc399805710b20c2c4a782dd026224fc4a382c500be243419a82d100c728344a140578a9213f417081a304aa3cfc04c84a51cd2032409c8237097a2ca422c806300ae038c0c041938c2207ec14e81931cdd07ee105852903f62502105c101074221620fdc611096e040442c861f1df2250c1cd8193055213540e88317034300f40fa41938202216445d810d0c3e3be44a1827d0e1e1b7c1cd821f0752026c0938481121a3c9c49882e113c22ca435383350256251c02f893e8313389c7b68f3c82b303ec1648ddc8287357c65083711ab504de0d08575054a278a063c8e50d7619043728c6f018d03fe1848bff0939036612d8222815736e46d7835d1b6902861b781fa812707ac2214087807a0082041c28907c9015601b85e2802f005c067405380ca0a241ee40178166033c04181ef096a12bc00b82a905ee283402982cb058e21ac34e8e4d1f060404163831d059610142ea821708260562029c017141a0bdc1548083095e12d40f681ef020238bc726805303260b14401825e80a7393408084ef00a6051c0b282c51f060c7410b8331129e2524205805480a739340a682d510d6082c0294017810612bc25a81ed03de040400b8087028e06ac164816516d23bb40498ddd06620f6a049ca83063a0cc41a440878cea0534155810110d60b34043826d08aa062416682b7065e120c5c9810102a60c7454182170491021e166886b0202024c0298037162e050c26b8a830601005e04182ab03da040416780b905ae06ac04480871dda19d477e8095074e2b1400e813b15061d7400b831d1afd02164a489d71372245407f89ce8107033c0428083011206ac06c810103ea053433a8b6901a606f448f873f01ae)))) (q (q (ReplayFast.packedGroup 6 0x6400980330112003416585b1028e00ec0288e870e4600f4164808708ae148c46f8d5b1ac633944b88d5480a300f401d8033059601447c688df0285014600980890596001c291403b807a0b2400c803b08f200cc7c68f170306002c07d8ddd052e01dc2bd84cb00a100ee00c80331d0e00f4164803b1ce2110401a804f052e0a4c088807307b6014649a83ba809f377407d403b8306126c14b4019807600640af808900260b2c00a852301b601366c18d7f06ea329a01dc01902b605540af8089001a00cc00982cb002a148c01d8053015a018407c81f103f20a3415683c713f211c41a7403b80320b240af8e870112004c16580150a4600cc026803b055901360ad8155009e274c03a804d01f1013e21e84411476302414980f6809b070414940198026005401980190b9605540af815b0b863c4402881f3023203340268089001a0a44027806080eb056c0aa807480a311b400a857900a101d608980f880a300640448015001a38cc33d80b1009f02b408340198592004c73380890596005429185b1036e036c6c28f11181234246ac846904821d0433781c502be084a00ac2c3000e1c8a009c4190066004c2fc87230a16143c16480151e423f240ed8019048e0a5200ac0130066038428a850b01120b2c46f80db1ab9004e20c80150026013c1608e14809f00540038012802b10640198f2303b63a1c16480748027013c019841901120b2c46f801302be0dcc01e81cb09421202009c2cb11be013c1648033083202240098051096a3cbc06d851701c5004e1378271002a004c226874280a300cc04482cb028e01441a0851706b2022c046841d0395014620c8033007a39c41b9404f8592048c03a81df036e15fa01fc61b1e1500ce01f82c91e5e030c04482cb01b6145c019403f8112030c165852301a20b24028804f01ae00ce06882c9009e00cc2d88147014e377401f40d789420dec06d40d18186014404482cb0a2e00842e980c906820ec2066c1230b86022416585cb08f6174c471849c8187001c1cb82c900a2013c044800d010e1c8c284850b07fa105c0b788f50185021e06680e70229014616480511bba0344019808901f601b4212405181a201b4044842500a100fe6848d5919d200fc4fd4051809e00cc0288087028e022a028c05101120b2c28b40d1810e0144027803301120b2c0a3812505560a0c0d3808b06621ff2045c1490635021e2e580890596170c0ae808700ca0084212806f05160aaa043c05111c60342028c00701120034028816501cd014630d8f530a69013e028803d011200840274051807a021c04482cb011610641558723035200d40a2852307de0142045c08703de07a401980890596022c6c68d6f06ca3612045c3411b02359c6988c6302d209a467440878112021a029c03d055900ce0198089001a058c02980e70662014c0f6803302c61c8c164815f01120b2c0458e8101e9022e12185230559014e01981630e463a1c164815f01120b2c08a8053007a274c0f4844118120aac14d818b034e0ab2029c03302c61c8c08a815b0592057c04482cb03ea0aac49b82870a46042c47a84a106b100ce04480210066022c23b83d70076022400682cb0b620f1c0038105036e032458b84870592014c06d8c091b0a34246ba8d591afe35f412084c501c900ce044800d0596062c068803b07ae00cc00381050eb20324249852301b60ec2068c0890041029e6848ce9049e3612044c0cf059604ac0448b61014e1a0406880b718c6035c09a801b083236146c18461007a35fc6848b5b1262250c1ae84b281af0f3c044c0d10d022d84044810101b21cfc0ac818102be035c07981cf1a1103ce6748d67028e11ac07941819ace035c0a3818102be33a20c0cd8508ce03ca0acc2cb02572d8400480a7020228e206cc451088a06ec15f8e4b09da059449a80d90f9e1f447b387c881a306ac77681ab019e08440698009003606ac08082c9028e173c0c081b702020c7422780a902b2034409588c901660c6a0c0c1ab1f1a0c3c068406b899613c40358101018d05fe2f3861b157905f608080e10f8e2a0a0bbcccf0a42334200fc01f0012108c20f896c827f00240e3413d847a0ddc4a541398036034a029c0e1048a148a001c00300a503e600180f88023000c008412b800609d2092c0030861048e00184da819b000c066407b800601ea08cc00307090136001804c8217000c092406f800601ba07bc003023103c6001891e80cb000c032406180060182063c47908ee00840fc409b834a097427d809b018e1a2a075c61b1da5035600180f101aa07da050c0a11b9a0d5c6e940a59de2135c0c04069814a02a41268ab11ce210f471a403180d23e24018406987a6005e00180168063000c0538337037600d439f80eb014a062c0c289d302be00c421e8201027a39ea00dc01b00d207ac558833301523a42071cd811aba2f4c6c240839b0212246b84069803600d40e78031849a000c00b81f68037029c051801b040e0adc001803100360fac05380a9047e028c107808303e2005c03484a3089a081c00480a5031602dc75682c7059217240cd82ab00ca09e4194857301c6318c4468d711a62009429940838062006c05381ed09ae00245d7830080d300c40048d0f001234241b283311a0d012e232845f1b1500c600d81f500060fac05380a3041e) (q (ReplayFast.packedGroup 6 0x7e0088d85079e109a008c05b0022342400f83d1072233a200fc4270023158c00880011b02013c67480011b02359c63181eb1a6200b400f401186620f441e485630021016e2b1805b00f20f441e4833100230204008806a80f3016c2b180011b02013c15e8ce880b719b436385631a12016c03c804f19d20f3424e86eb061101e62348c63004a19ac396866d0c9219943788d7d0a8a0f441e48ce9149635fa02dcc631b021d5c6b383d10792016a036c30d0ce6342400081ef1b01016e0508d7e8073004c04484ee803f01e40228d8103de357401382fb0d821b24338863900b6007c13d82a31ab2387429f8de4803f007c6c0402d9a62359c631802704f20bec3608671003f0ac41978d708003359c631802705fa2dbc3ab80010d821a4c01c8ce90126158c01683fd00da35641a480dd0a8e02340848b37013a007c2c18117032e025a036c7570d9218e436086f10ce20a7401382fd04ca07a40528d311afa06d4036804515d6037c169807f09d2188c02d8099033e04ba016c0011ace318c3ab86c10de200e467480930d9218e4338829d004e35fc016826503d202946988d7d00da011457582d300fe13a402d809907d2067c177402d9afe33a46b38d59031a151c01a802d0139029671381e904f22afc69840939b0a0f2c7d5806a807300e403cc3d31b0900e66b38c6308ba1d5c362872d00720f0c6be8545079a35fc016856a8003359c63180271aba1d5c364864b0c7201e4674811d0002016a03ccd5d18c6359c3ab86c30c4e1b1439680791f12361203cc0390b0e159c01683cd1afd01b608d875680d700f424e404f9b0a359c02781ef0801013e6b38d7d01be318c0658d5c805b16dc78b8d82802b0ccc219849e8017002c2b4400f814a0f241df832b06620c4c18880151c421cd42848185001e024c29b400f9892040400683ab1bee003c7cb8956802b0cac1df83c9014a0cc403c80a5066214dc04783cf077e0f441e4806b014a0cc41888015020200344c187110422396c26c889b1d4a047c1b6872f014e12b4036804f195e31f4016822a809f02f41af804e814f32a41aa8d78814b0cac05380db0156023c25080a5007a23d2055c0c911c60e22053c08f019d01ae05580a700260024195833100d60842053c33107920efc19580a700f202ae004808f019e128203cc53704d60fcc1fb81851c4201e2053c0090656029c055853701c2084407783888157029c1d983c9011e0cac06780c51e9a036c24c84ef1de2040c42a884f0332228c44f88a710e204342ba82e10f1608c409840a787920f3c0478015019e0d02050cd7d1b0a34240168ce8811f00441988ab103f102066748d5d1b02318c6c280811af900de03480d280530fdc1fa85f300e6098c0b84011879e005c5588037011e00dc014801080db35f41a88d7680530cc4036802902f610e409281b0805301bc3fe802880ef1c0403b40038b96000a04dc009129502362a388b480d71cd4035853681130a7409384b7002614dc7378009011a00f423c8a6901110236737853700120a740358baf011302bc05c8308810f12dc0038115099e06fa03ec1931dad018622d81fa80a7005c0f8405186de0d94692404f987a31c405f8c60805b00b41c8866d0c92199437883af05a61024706404d814202aa021cddf03e9002e00580431f5601340438285051e07c2026c5d10b9e0f3c027400b8016010e2e885cf079e06a2005c55504e6002c7c781cf058e0adc16485d10312173c03e88df055602340a5403b9ba234a46d28cf71b72082463b40198202003438840138026173c16580890086013444980511412018401d83a300310136021806100a200ec04482cb0a4a00660098d83079e0062021c05300c2014404482cb00861bec4288229074a1042021c01300a6018402680890596047c2b182db0452278c2b98086803f007c0214097803e082a045c01f0e6101de00f872480eb007c390405380260b2c02880610112047c22581cd0d76190435b869f00ea00ec026856300ee021c2b989e3045228ac4548053044601f421582271342025c0b9812d04fe27c2029c0131f56014a03bc013059601d403080510112036c03b40878b9217040324077823e112c0e686b90e66021c2b189e30bc201dc2958906810f28ac454809b143101de2b189e3026e17842958a1e80eb0184028801301120b2c08f85631cde01d40e686bb0e2e1284765820d0a7204dc4b640759cde047c2b1895f10ba258403a896280c30224028800900ee128404480610596004c33480091cde047c2b186af010e05444b740878112218203bc2cb002600247378051011219a408f856312be21744b08075874a1abc4ae40618012147a028c0eb009b00ec0268331009f0384019404d80260224006804d0a221434224404d8026013c7d5804d03f1013e02681f9009a00ec0098f8901c217e416582c90306073c01e800b07be0a5c46f8920809b17e400982cb009e00ec16482ab009a3e240f481cf0306002c1ef829a809b00ec1648013011200343a8816f0ade06fc02780e111ea0e74026404f80260b2c7d5893702ba055c0098fab011207d408781f50ffa01bc05a403b8ba2004a019c0191b06080c6c440198032359c1b48d6880330d941574013883200cc01d82b3007600cc5d780190592013c00c808900260b2c29181290077) (ReplayFast.packedGroup 6 0x31fa016c0590e32199c313845f0946070c0318cc3005a2954001804c80c70cac65e405b807213ba02cc023187d00e625b8029007100b665a8cc3199e32340168cd280730ccc02c806f00c60eb42f480030656110c192832f00b6040400680c703f22c7427880770b22132c24f8179030a062c14b80ed083600e41fd406f80b60ffa031c003065e0404063852e80b7186c77c805980063a44221405380a607d201dc02100d600ec23180b704c2016408e832f19be1b746774059816e0174314863919be34ac364826880af14543e3404d82ee0002021cb85000100fe1e88020804b053404a80f88043000401080431b72000c6db8009004a01ac01f886707b2079a01fc021008636e4000803f18da11e405d8e711979009600080250042038475283f90a7501260048480804b00840218db90006364c0448024807f00840218db9000607e2012c0130042010c2778db88043000400484b71296012401f8db909ba013401080131d56137a010c001096e012401080cf1ead008602b803f1b7200940f68d93012219d418581d3035e0084037835280af01340248025000207b46c984b70a4601b41e68020809b000401f8049004a07b425b80091b6a06a40268013121a0244206830b0571013601f8001035201340398db9001212dc4a584dd009200940f68d9309be074c1a98020807f021c6da80571a96000401281eb1a3a07b4636803f0cca19f400484b7129613bc71980131b5e243403f8749081a0c2c1294057896e0f9c02484d7009a012426b891900e236bc6dc836100ae0f3405b8001004a07ac68e81ed1b2631b401f866d0c6e078c676405787fa0124000802503da364c00484b7129605840108bbd117218fc4214049800200940f6800903b6120201fc07500b211946dd808d1b71009600080091a6e012401f8d1d00ae08b40f88003000e397c6368045004a07fc246832f1b59015e0008049096e00fc7ab8053800e014a024c0431b72000c0fb403f896e11cc024803f162e36e2024cc6d08e634dc00080e11a96090c1178e710002002465e80cf068900fe02181eb09b2093401f404389b200046db8537010100fe2758918805311dc7db8003175d006e23e802a800f0f2c198803f08de12dc02b800709de0cbc00d80430dce00a2021c0fd01c20e3c0c28ead0dce1d9a01fc4b7000e0cc401f808d1b5606a201fc007007e148c00d403f800e003423784af0d3a0cc404681a9065e3bc406d804d1cb203a4099816b048900a606d8e4b009900662ee8e58800f033c19780070116006a003c3cb06620cbc03580070016040400c804d1cb20f040a68028804331b408e8cec8033027c2cc802b054a0f2c125400b8106006a003ce4d08de38bc067801b0cea053402d81af05f2002c03485e9052e03e2001c0070026000c0478b1c8007000c25b80070026260c010847700323a9401f8101001a0504021817e807f00f401040078006001c01f8049131100fe16b8007800e000e0358003007e0002001c02100d600f40648477001a036c277830711c6018c0558303071a0cb400181f4811f11dc010403f807e3d5a046c4b707b1022e070826281070cbc0a680cf002e022c198802101060f2c0264083865e12dc041808b80e6038413183cb078205c2041c73d0639016e1988021096e016c0a68a0d002e38bc1e583c1014605c418e804c80b712dc01f84b71ead006e19880010036020c04384b7011619d40a680f1035e0f2c00b825700b60e7c225408b8662020c0438bdf0531006e198801b01fe00ca00dc08b0662033c000806b05e239642098211011a006c717408d9cb2105416b408b800212dc06d4087896e384a041c033037a0c22010c06b00410206290809a80d7040403584ee80ff02440c8407d811e0cca03ccdcf1d1210ba03bc4b712e501d6012813e806300c416c406d809e111a035c5cf02cd019e09c80ce80cb040418e400f801e0002030c2cf00260b3202dc9bb077223a202bc1a91efe064202ac009060900fe02b82a9053a002401f8061129601540a98009127a002402789490aee002442c87f91d1212a202ac009129e08b40a986090012159449e89490f7607943db805b11760b7c2bb8e0700aa2bac245870f0a3a37d4090807480c3002402784a080ab381c3898747063e24f201fc04f00aa00fc28b4057809e145a02ac0e10552015402b81d103da05d402dc009117624f40a989490a02252a02bc0e100aa0b1c009804f04863a0402b80910662246202bc2c71d02004c0d0891903ae07d202ac0e10dda013c01084770c3a0aa415f80e103be1a7403285d30afe008423b844d010e13b2027ce4d01c21f1c15580cf16d203843e38009009e0e0476b807d00aa019c12c853d06f1013e00488ba803f3eac00b40118012000600883bd00220efc00f80011b0211cc210401f803e013c0fc401f803e01b46b3401f803e36141e28010803f109c02b8ce91a120e4433386270cca18942348c63004600441d48b6f00b635c41988d81003e0184321832315a229542a185410b063d7c27d807680b70cac213405787860042027c331084d00b62c38642803f318c6c08d090672199c313866d0c6e1994312845f004a06cc00883a916de35c4041816d05fe2acc5688a550e3a015c2c0858309fe12fc261808a802300446c283cf003e0f2c24e8f8d0065))) (q (ReplayFast.packedGroup 5 0x33c080800b10d610d402083430109002e1558010800f004400b8563053a001c080801500160e7c45b8a0d033a103447c89030c3201e4484400b82a6004400b856300160a740038101003e0e7c26883150032249a00fc6110346004400b8563053a103403c8007073e04044e540198c220f8a00ac0110016033c03e83150202001c04f80170ac60a74015861107c60e7c1bf4011802a033c00f806b00320074008853d00fa177413184b50a26194416b4011803a01ac00c800702021664108809f035a00ac0088009040a13d435b8747004a07e41968256804b040400c80070056183c00880cf00fa128c7d6821a803b06ac035801d000d007e0038101089d007633a814d00ce03c41084019800e040471780a90639005600c801d019e004c01a801f00aa00f400a814e803b006400e861d0abd007603580cf003e00d400c8007037639c4558814f00c210fc0ed81e10b46253409d801d00e6006c22980e105e1006e0328006802b3b1400a4019819e01a410e81af006e033a008c0070202006c04f40078022001c00180490016010c003801f019d004600c84650022070c00380030092040405b80250002013c3a2808100be011c6e2849f039205f2012c1c300a500660038003002202dc0e1843b065619cc01040118016001e0678011004a016408e803f005a001c03583cd0d05001e01880010a7a07e40038059001200fc016807300320fc41a9803a807f00c40168001001201ac010843700a234a2018c0cf00aa00940088049000200240358059023a33d40188e2f1cdd00960008011016e01b406782eb035e38bc02c805d00d218d401286a504f20a9a016c33103f200b40088049019e0004035874519ea047403680691c5d00b6186803e802300440358da508c211646d380071b4500460088c69016e018c6d181eb1a6a01145a4802c80c70124251806280233464008845f08d600b46d1401198d2346405b80110eca011c6cc832f0092018e000806b19210166035805900920004198874480b30044010806b009200043a28055086e314202ac473063101260808011129500b61988020804f0004016802707da3232013c027009200e429b40498002009c0678ccf01023344001804900aa0f642554049804e333c000808119a2000c0fb81db004e333c000808119a2000c024404d80723bda013c1eb005a30fc013804d192a01142c2802d000e334c61f802705f5013603183cd00c6013402c406398fe01640318cb5023a30fa031c02d03de07a461f8ccf000208d464a4059991a19cc016404d805a0c3478881a8805b32f41e78cbd005a00f4646402d997a0cc4667802d007e) (q (ReplayFast.packedGroup 3 0xa62000c001009a04f2000c00b000e02cc1eb8cad00020dac6c4400b800e00f468783310096362c6758c6700461c64332866d0cce000431286370c4e3e9c01740078532004401940038072384c02d8013001a000c014849c80070024014800300b6004c01c800d1c260054013802106e21242001c03d00b6174c78885cb002e038403d85c308f2004c00180d50016132c003401780b6004c00683b700b5001e003807e802b001c2504011800e2f7a005c00b08a90036003809080170034003c01d0022006c50680170016001c2b782d68017006c506800b00ae02a406780c10022005c2a8856d03b9001e00d8007141a) (ReplayFast.packedGroup 0 0x280030012016c00040038006004c004800d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22934 : (runProg 6 (evenMask 217) (s22934,get4 s22934 0) p22934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h38 h68 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4413 u26 26) u90 90) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1048,(R Z5730 u124 124),Z1048,Z1048⟩,⟨Z2351,(R Z6632 u104 104),Z2351,Z2351⟩,(R u127 Z3261 127)⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1369,Z6038,Z1369,Z1369⟩,⟨Z2593,Z6899,Z2593,Z2593⟩,Z3528⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z5043 u76 76) u107 107) u112 112),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6200,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),Z7200,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩,⟨⟨(R u79 Z746 79),(R Z5416 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1998,(R Z6394 u88 88),Z1998,Z1998⟩,⟨Z3073,(R (R Z7549 u88 88) u104 104),Z3073,Z3073⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1092,(R (R (R Z5858 u107 107) u112 112) u124 124),Z1092,Z1092⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6691,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u15 Z320 15),(R Z4894 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R Z6074 u104 104),Z1401,Z1401⟩,⟨Z2645,(R Z6947 u88 88),Z2645,Z2645⟩,Z3578⟩,⟨⟨(R Z588 u44 44),(R Z5168 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1788 u36 36),Z6232,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2872,Z7255,Z2872,Z2872⟩,Z3771⟩,⟨⟨(R u15 Z764 15),(R (R Z5504 u112 112) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z2045 38),Z6488,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3153 127),(R Z7669 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4718 u112 112),Z88,Z88⟩,⟨(R Z1176 u88 88),(R Z5955 u68 68),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2527 113),(R Z6727 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨Z370,(R (R Z4944 u76 76) u86 86),Z370,Z370⟩,⟨Z1493,Z6104,Z1493,Z1493⟩,⟨(R u49 Z2707 49),Z6999,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5329 u26 26) u86 86) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1897,Z6288,Z1897,Z1897⟩,⟨(R u49 Z2914 49),(R Z7401 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3849⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6560,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u94 Z3210 94),Z7768,(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R Z4264 u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z4793 u86 86) u107 107),Z194,Z194⟩,⟨(R Z1204 u20 20),(R Z6000 u68 68),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u49 Z2546 49),(R (R Z6798 u68 68) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6156,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2769 38),Z7051,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3682⟩,⟨⟨Z715,(R Z5370 u86 86),Z715,Z715⟩,⟨(R u38 Z1934 38),(R Z6356 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2961,(R Z7510 u88 88),Z2961,Z2961⟩,Z3881⟩,⟨⟨(R u84 Z951 84),(R (R (R Z5586 u26 26) u90 90) u124 124),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2212 u44 44),Z6599,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3241 63),(R Z4348 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4470,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1071 u86 86),(R Z5747 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2358,(R Z6644 u104 104),Z2358,Z2358⟩,(R u63 Z3266 63)⟩,⟨⟨Z284,Z4827,Z284,Z284⟩,⟨Z1376,(R Z6048 u88 88),Z1376,Z1376⟩,⟨(R u49 Z2597 49),Z6905,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3542⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5054 u76 76) u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6211,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),(R (R Z7208 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩,⟨⟨(R u79 Z750 79),(R (R Z5420 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2024 u104 104),(R Z6400 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3094 u44 44),(R Z7562 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1100 u30 30),(R Z5868 u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6699,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z335 79),(R (R Z4899 u112 112) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u84 Z1425 84),Z6087,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6955 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3591⟩,⟨⟨(R u15 Z620 15),(R Z5183 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1817 u107 107),Z6244,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2880,(R Z7276 u104 104),Z2880,Z2880⟩,Z3799⟩,⟨⟨(R u15 Z768 15),(R (R Z5516 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,Z6538,Z2083,Z2083⟩,⟨(R u127 Z3164 127),Z7683,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4738 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R Z5964 u68 68),Z1181,Z1181⟩,⟨(R u113 Z2531 113),(R Z6731 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3418⟩,⟨⟨Z378,(R (R Z4949 u76 76) u86 86),Z378,Z378⟩,⟨(R u94 Z1536 94),(R Z6114 u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2731 113),Z7013,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩,⟨⟨Z678,(R (R (R (R Z5336 u26 26) u86 86) u90 90) u112 112),Z678,Z678⟩,⟨(R Z1920 u102 102),Z6302,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2929 49),Z7432,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3861⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R (R Z5573 u26 26) u90 90) u107 107) u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6566,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u94 Z3216 94),(R Z7799 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4798 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1260 u26 26),(R Z6014 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2550 49),(R (R Z6822 u68 68) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3491⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6168,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2800 u102 102),(R (R Z7088 u88 88) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3690⟩,⟨⟨(R u15 Z726 15),(R (R Z5395 u86 86) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1938 38),(R Z6368 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7527 u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R (R Z3918 u26 26) u90 90)⟩,⟨⟨(R u84 Z998 84),Z5605,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2302,Z6607,Z2302,Z2302⟩,(R u127 Z3249 127),(R (R Z4374 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4510,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,(R Z5752 u124 124),Z1077,Z1077⟩,⟨(R u38 Z2368 38),Z6659,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4854,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1387,Z6056,Z1387,Z1387⟩,⟨(R u113 Z2622 113),Z6915,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3550⟩,⟨⟨(R u79 Z550 79),(R Z5085 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z6220,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u127 Z2849 127),(R Z7214 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5429 u26 26) u90 90) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z6436,Z2029,Z2029⟩,⟨(R u63 Z3126 63),Z7644,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4638,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,(R Z5872 u124 124),Z1139,Z1139⟩,⟨Z2478,Z6707,Z2478,Z2478⟩,Z3351⟩,⟨⟨(R u79 Z344 79),(R Z4906 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1468 u30 30),Z6092,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u100 Z2685 100),Z6972,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3613⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6260,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2896,(R (R Z7313 u88 88) u104 104),Z2896,Z2896⟩,Z3826⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5528 u26 26) u90 90) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2107 u42 42),(R Z6544 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3177,Z7744,Z3177,Z3177⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4749 u76 76) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R (R Z5975 u68 68) u88 88),Z1190,Z1190⟩,⟨(R u113 Z2536 113),(R (R Z6757 u68 68) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3437⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4954 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6130,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2739 113),(R Z7020 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩,⟨⟨(R Z695 u30 30),(R Z5341 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1926 38),Z6320,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2943 113),(R Z7472 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩,⟨⟨Z917,(R (R Z5578 u26 26) u90 90),Z917,Z917⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6572,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u94 Z3222 94),(R Z7821 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩,(R (R Z4298 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1283 u90 90),(R Z6024 u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2570 113),(R (R Z6856 u68 68) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3498⟩,⟨⟨(R u65 Z447 65),(R Z4999 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1630 u30 30),(R Z6179 u88 88),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7145 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3697⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5406 u86 86) u107 107) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1942 38),(R (R Z6374 u88 88) u104 104),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7532 u88 88) u104 104),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R Z3987 u86 86)⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R Z5648 u112 112) u124 124),(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨Z2326,Z6618,Z2326,Z2326⟩,(R u127 Z3253 127),(R (R Z4392 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4534,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1083,(R (R Z5833 u112 112) u124 124),Z1083,Z1083⟩,⟨(R u106 Z2393 106),Z6668,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z308 15),Z4880,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,Z6067,Z1392,Z1392⟩,⟨(R u113 Z2633 113),Z6934,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3560⟩,⟨⟨Z576,(R (R (R Z5113 u26 26) u90 90) u124 124),Z576,Z576⟩,⟨Z1783,Z6227,Z1783,Z1783⟩,⟨Z2859,(R Z7231 u104 104),Z2859,Z2859⟩,Z3763⟩,⟨⟨(R u15 Z760 15),(R Z5462 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2038,Z6460,Z2038,Z2038⟩,⟨(R u63 Z3139 63),(R Z7653 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4680 u107 107) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1155,Z5915,Z1155,Z1155⟩,⟨(R u49 Z2515 49),(R Z6713 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨Z359,(R (R Z4937 u76 76) u86 86),Z359,Z359⟩,⟨(R u94 Z1479 94),Z6098,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2700,Z6980,Z2700,Z2700⟩,Z3617⟩,⟨⟨(R u79 Z648 79),(R (R Z5325 u86 86) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1875 38),Z6280,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7363 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2119 106),Z6555,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3198,(R Z7752 u104 104),Z3198,Z3198⟩,(R (R (R Z4258 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4785 u26 26) u86 86) u90 90),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1197,(R Z5992 u68 68),Z1197,Z1197⟩,⟨(R u49 Z2542 49),(R (R Z6779 u68 68) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3456⟩,⟨⟨(R u1 Z408 1),(R Z4963 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,Z6140,Z1553,Z1553⟩,⟨Z2753,Z7036,Z2753,Z2753⟩,Z3671⟩,⟨⟨Z708,(R (R Z5350 u86 86) u124 124),Z708,Z708⟩,⟨(R u38 Z1930 38),Z6338,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2953 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩,⟨⟨(R Z941 u20 20),(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2182 106),Z6588,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3234 63),(R Z7832 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4306 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4815 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z6032,Z1341,Z1341⟩,⟨(R u113 Z2574 113),(R Z6881 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3505⟩,⟨⟨Z455,(R Z5009 u76 76),Z455,Z455⟩,⟨(R Z1657 u88 88),Z6194,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2811 63),Z7170,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3706⟩,⟨⟨(R u79 Z742 79),(R (R Z5412 u86 86) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1950 38),(R Z6387 u88 88),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u63 Z3037 63),(R Z7542 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R (R u84 (R Z1022 u68 68) 84) u88 88),(R (R Z5703 u112 112) u124 124),(R (R u84 (R Z1022 u68 68) 84) u88 88),(R (R u84 (R Z1022 u68 68) 84) u88 88)⟩,⟨Z2345,Z6624,Z2345,Z2345⟩,(R u127 Z3257 127),(R (R Z4409 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4415 u26 26) u90 90) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1063,(R (R Z5739 u107 107) u112 112),Z1063,Z1063⟩,⟨Z2352,(R Z6638 u104 104),Z2352,Z2352⟩,(R u127 Z3263 127)⟩,⟨⟨(R u38 Z263 38),(R (R Z4823 u26 26) u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1370,Z6040,Z1370,Z1370⟩,⟨Z2594,Z6902,Z2594,Z2594⟩,Z3531⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5044 u76 76) u107 107),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6203,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2829,(R Z7202 u88 88),Z2829,Z2829⟩,Z3733⟩,⟨⟨(R u79 Z747 79),(R (R Z5417 u86 86) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2001,(R Z6395 u88 88),Z2001,Z2001⟩,⟨Z3082,(R (R Z7550 u88 88) u104 104),Z3082,Z3082⟩,Z4017⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4544,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5859 u107 107) u112 112),Z1095,Z1095⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6692,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z328 79),Z4895,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,(R Z6076 u104 104),Z1404,Z1404⟩,⟨Z2647,(R Z6949 u88 88),Z2647,Z2647⟩,Z3579⟩,⟨⟨(R Z590 u44 44),Z5169,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1789 u36 36),Z6236,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2874,Z7256,Z2874,Z2874⟩,Z3773⟩,⟨⟨(R u15 Z765 15),Z5507,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z2046 38),Z6492,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3154 127),(R Z7670 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4735 u76 76) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1177 u88 88),(R Z5956 u68 68),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2528 113),(R Z6728 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3399⟩,⟨⟨Z371,(R (R (R Z4946 u76 76) u86 86) u107 107),Z371,Z371⟩,⟨Z1499,Z6106,Z1499,Z1499⟩,⟨(R u49 Z2717 49),(R Z7002 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3633⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5332 u26 26) u86 86) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,Z6292,Z1911,Z1911⟩,⟨(R u49 Z2917 49),(R (R Z7404 u88 88) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3854⟩,⟨⟨Z864,(R (R Z5563 u26 26) u90 90),Z864,Z864⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6562,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u94 Z3212 94),(R Z7769 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4795 u86 86) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1208 u20 20),(R (R Z6002 u68 68) u104 104),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u49 Z2547 49),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3467⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6159,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u38 Z2773 38),Z7080,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3684⟩,⟨⟨(R u94 Z716 94),(R (R Z5371 u86 86) u124 124),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1935 38),(R Z6362 u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2965,(R Z7511 u88 88),Z2965,Z2965⟩,Z3882⟩,⟨⟨(R u84 Z952 84),Z5587,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2214 u44 44),Z6600,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3242 63),Z4349⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u86 86),(R (R Z5748 u112 112) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2362 38),(R Z6648 u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z294 u86 86),Z4835,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1377,Z6050,Z1377,Z1377⟩,⟨(R u49 Z2598 49),Z6907,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3545⟩,⟨⟨(R u15 Z518 15),(R Z5055 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6212,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),(R Z7211 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3741⟩,⟨⟨(R u79 Z751 79),(R (R Z5423 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2025 u104 104),Z6410,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3096 u44 44),(R Z7564 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4037⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4552,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1102 u30 30),(R (R Z5869 u112 112) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2475 u44 44),Z6700,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3325⟩,⟨⟨(R u79 Z340 79),(R Z4900 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6088,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6956 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3593⟩,⟨⟨(R u15 Z621 15),Z5186,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6246,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2883,(R Z7277 u104 104),Z2883,Z2883⟩,Z3800⟩,⟨⟨(R u79 Z786 79),(R (R Z5518 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2096,Z6539,Z2096,Z2096⟩,⟨(R u127 Z3165 127),Z7685,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4740 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1184,(R Z5966 u68 68),Z1184,Z1184⟩,⟨(R u113 Z2532 113),(R Z6749 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3420⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R (R Z4950 u76 76) u86 86) u124 124),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u94 Z1542 94),(R Z6116 u88 88),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2732 113),Z7014,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩,⟨⟨Z684,(R (R (R Z5337 u26 26) u86 86) u90 90),Z684,Z684⟩,⟨(R Z1922 u102 102),Z6310,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),(R Z7446 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3862⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5574 u26 26) u90 90) u107 107),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6567,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u94 Z3218 94),(R Z7800 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩,(R Z4284 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4799 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R Z6016 u68 68),Z1273,Z1273⟩,⟨(R u49 Z2551 49),(R Z6827 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3493⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,Z6170,Z1606,Z1606⟩,⟨(R Z2801 u86 86),(R Z7093 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3691⟩,⟨⟨(R u15 Z730 15),(R (R Z5403 u86 86) u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1939 38),(R Z6370 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7528 u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u84 Z1000 84),(R Z5628 u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2315,Z6608,Z2315,Z2315⟩,(R u127 Z3250 127),(R (R Z4378 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R (R Z5824 u107 107) u112 112),Z1079,Z1079⟩,⟨(R u106 Z2380 106),Z6660,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4855 u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1388,Z6062,Z1388,Z1388⟩,⟨(R u113 Z2623 113),Z6916,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3553⟩,⟨⟨(R u79 Z555 79),(R (R Z5088 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z6222,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u127 Z2850 127),Z7225,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩,⟨⟨(R u79 Z757 79),(R (R Z5430 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z2032 38),Z6444,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3127 63),(R Z7645 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4646,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,Z5886,Z1148,Z1148⟩,⟨(R Z2479 u44 44),Z6710,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3352⟩,⟨⟨(R u79 Z346 79),(R Z4910 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1470 u30 30),Z6094,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u84 Z2686 84),Z6974,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3614⟩,⟨⟨(R u79 Z645 79),(R Z5316 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),Z6264,(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R Z2906 u104 104),(R Z7318 u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5529 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2108 u42 42),Z6546,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3182,Z7746,Z3182,Z3182⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4754 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1191,(R (R Z5976 u68 68) u88 88),Z1191,Z1191⟩,⟨(R u113 Z2537 113),(R Z6762 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3451⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4955 u76 76),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6132,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2743 113),(R Z7021 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩,⟨⟨(R Z697 u30 30),(R Z5344 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1927 38),Z6327,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2946 113),Z7486,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩,⟨⟨Z935,(R (R (R Z5579 u26 26) u90 90) u124 124),Z935,Z935⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6574 u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u94 Z3223 94),(R Z7828 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4811 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1285 u90 90),(R Z6027 u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2571 113),(R (R Z6865 u68 68) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3500⟩,⟨⟨(R u65 Z449 65),(R Z5004 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1631,Z6182,Z1631,Z1631⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7154 u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3699⟩,⟨⟨(R u15 Z735 15),(R Z5409 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1943 38),(R (R Z6375 u88 88) u104 104),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3018,(R Z7537 u88 88),Z3018,Z3018⟩,(R (R Z3993 u26 26) u90 90)⟩,⟨⟨(R (R u84 Z1018 84) u88 88),(R Z5650 u124 124),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2342,Z6619,Z2342,Z2342⟩,(R u127 Z3254 127),(R (R Z4404 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1086,(R Z5835 u124 124),Z1086,Z1086⟩,⟨(R (R Z2398 u102 102) u112 112),Z6671,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z309 15),(R Z4881 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,Z6068,Z1393,Z1393⟩,⟨(R u113 Z2634 113),(R Z6939 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3561⟩,⟨⟨Z577,Z5140,Z577,Z577⟩,⟨Z1784,Z6228,Z1784,Z1784⟩,⟨Z2860,Z7236,Z2860,Z2860⟩,Z3764⟩,⟨⟨(R u15 Z761 15),(R Z5486 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2039,(R Z6466 u104 104),Z2039,Z2039⟩,⟨(R u63 Z3140 63),Z7658,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4684 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z5918,Z1167,Z1167⟩,⟨(R u49 Z2524 49),(R Z6714 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩,⟨⟨Z365,(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),Z365,Z365⟩,⟨(R u94 Z1480 94),Z6099,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2701 49),Z6993,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3618⟩,⟨⟨(R u79 Z656 79),(R Z5326 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,Z6282,Z1885,Z1885⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7381 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5539 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2135 u107 107),Z6556,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R Z3200 u30 30),(R Z7753 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R (R (R Z4259 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4786 u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1198,(R Z5995 u68 68),Z1198,Z1198⟩,⟨(R u49 Z2543 49),(R Z6790 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3458⟩,⟨⟨(R u1 Z411 1),(R (R Z4964 u76 76) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6142 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2765 38),Z7038,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3672⟩,⟨⟨(R u94 Z709 94),(R Z5365 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u38 Z1931 38),Z6344,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2955 113),(R Z7502 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z2187 106),Z6591,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3235 63),Z7849,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4818 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z6034,Z1343,Z1343⟩,⟨(R u113 Z2575 113),Z6884,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3506⟩,⟨⟨Z459,(R (R Z5010 u76 76) u124 124),Z459,Z459⟩,⟨Z1659,Z6195,Z1659,Z1659⟩,⟨(R u63 Z2814 63),(R Z7188 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5413 u86 86) u112 112) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1978,(R Z6388 u88 88),Z1978,Z1978⟩,⟨(R u127 Z3057 127),(R Z7544 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3998⟩,⟨⟨Z1023,Z5727,Z1023,Z1023⟩,⟨Z2347,Z6627,Z2347,Z2347⟩,(R u127 Z3258 127),(R (R Z4410 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4418 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1064,(R Z5743 u112 112),Z1064,Z1064⟩,⟨(R u38 Z2356 38),(R Z6640 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3264⟩,⟨⟨(R u38 Z267 38),(R (R (R Z4824 u26 26) u90 90) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1371,Z6042,Z1371,Z1371⟩,⟨(R u49 Z2595 49),(R Z6903 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3536⟩,⟨⟨(R u106 Z492 106),(R Z5048 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6204,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7203 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩,⟨⟨(R u79 Z748 79),(R (R Z5418 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2002,(R Z6396 u88 88),Z2002,Z2002⟩,⟨Z3084,(R (R Z7551 u88 88) u104 104),Z3084,Z3084⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4546 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1097 u30 30),(R Z5865 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6695,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨(R u79 Z331 79),Z4897,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1413,Z6079,Z1413,Z1413⟩,⟨Z2652,(R Z6951 u88 88),Z2652,Z2652⟩,Z3585⟩,⟨⟨Z618,(R (R Z5179 u107 107) u112 112),Z618,Z618⟩,⟨(R u100 Z1797 100),(R Z6238 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2875,(R Z7274 u104 104),Z2875,Z2875⟩,Z3774⟩,⟨⟨(R u15 Z766 15),(R (R Z5510 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2050,Z6535,Z2050,Z2050⟩,⟨(R u127 Z3162 127),(R Z7671 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4134 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4736 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1179 u88 88),(R Z5960 u68 68),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2529 113),(R Z6729 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3412⟩,⟨⟨Z372,(R (R Z4947 u76 76) u86 86),Z372,Z372⟩,⟨(R u94 Z1529 94),Z6108,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2719 49),(R Z7009 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩,⟨⟨Z669,(R (R (R (R Z5334 u26 26) u86 86) u90 90) u107 107),Z669,Z669⟩,⟨(R Z1918 u102 102),(R Z6294 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),(R Z7407 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3858⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R (R Z5564 u26 26) u90 90) u124 124),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u106 Z2170 106),Z6563,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u94 Z3213 94),(R Z7779 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4796 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R (R Z6004 u68 68) u104 104),Z1235,Z1235⟩,⟨(R u49 Z2548 49),(R (R Z6802 u68 68) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6164,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2781,(R Z7083 u88 88),Z2781,Z2781⟩,Z3686⟩,⟨⟨(R u94 Z717 94),(R (R Z5393 u86 86) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1936 38),(R Z6363 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2976,(R Z7523 u88 88),Z2976,Z2976⟩,Z3883⟩,⟨⟨Z960,Z5600,Z960,Z960⟩,⟨Z2295,(R Z6602 u104 104),Z2295,Z2295⟩,(R u63 Z3247 63),(R (R Z4370 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4482,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u86 86),(R Z5749 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2363 38),(R Z6650 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z295 u102 102),(R Z4836 u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1381,Z6052,Z1381,Z1381⟩,⟨(R u49 Z2610 49),(R Z6910 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3546⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,Z6218,Z1712,Z1712⟩,⟨(R u127 Z2846 127),(R Z7212 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2027 u104 104),Z6412,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3124,(R Z7566 u88 88),Z3124,Z3124⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4628 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z5870 u112 112),Z1129,Z1129⟩,⟨(R Z2476 u44 44),Z6703,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3327⟩,⟨⟨(R u79 Z341 79),(R Z4901 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,Z6090,Z1447,Z1447⟩,⟨(R u84 Z2680 84),(R Z6957 u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3595⟩,⟨⟨(R u15 Z622 15),(R Z5187 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1847 100),Z6248,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2884,Z7290,Z2884,Z2884⟩,Z3820⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5519 u26 26) u90 90) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2104 u42 42),Z6540,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3166 127),(R Z7734 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4747 u76 76) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1185,(R Z5968 u68 68),Z1185,Z1185⟩,⟨(R u113 Z2534 113),(R (R Z6750 u68 68) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3432⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4951 u76 76) u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6120,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2733 113),(R Z7018 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩,⟨⟨Z689,(R (R (R (R Z5338 u26 26) u86 86) u90 90) u124 124),Z689,Z689⟩,⟨Z1923,Z6311,Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z7466,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩,⟨⟨(R u84 Z906 84),(R (R (R (R Z5575 u26 26) u90 90) u107 107) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6568,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u94 Z3219 94),(R Z7801 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩,(R (R Z4290 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4802,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R Z6019 u68 68),Z1274,Z1274⟩,⟨(R u113 Z2568 113),(R (R Z6841 u68 68) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3495⟩,⟨⟨(R u65 Z441 65),(R Z4988 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1628 u30 30),Z6172,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7130 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3694⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5404 u86 86) u107 107) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1940 38),(R Z6372 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u106 Z2997 106),(R Z7529 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3978⟩,⟨⟨(R u84 Z1005 84),Z5629,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2318,Z6615,Z2318,Z2318⟩,(R u127 Z3251 127),(R (R Z4380 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1080,(R Z5825 u107 107),Z1080,Z1080⟩,⟨(R u106 Z2381 106),Z6663,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4856,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1389,Z6063,Z1389,Z1389⟩,⟨(R u113 Z2624 113),(R Z6925 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3555⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z5111 u26 26) u90 90) u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1765,Z6223,Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z7228,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩,⟨⟨Z758,(R Z5460 u112 112),Z758,Z758⟩,⟨(R u38 Z2033 38),Z6454,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3128 63),Z7648,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4676 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1153,Z5890,Z1153,Z1153⟩,⟨(R u49 Z2509 49),Z6711,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3355⟩,⟨⟨Z349,(R (R Z4917 u76 76) u112 112),Z349,Z349⟩,⟨(R Z1471 u30 30),Z6095,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z6975 u104 104),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3615⟩,⟨⟨(R u79 Z646 79),(R (R Z5323 u86 86) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,(R Z6268 u104 104),Z1871,Z1871⟩,⟨(R Z2907 u88 88),(R Z7336 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5530 u26 26) u90 90) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2115 106),Z6547,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3188,(R Z7750 u104 104),Z3188,Z3188⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R Z5982 u68 68),Z1192,Z1192⟩,⟨(R u113 Z2540 113),(R Z6776 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3452⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4958 u76 76),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6136,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2744 113),Z7032,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨(R u94 Z703 94),(R (R Z5346 u86 86) u107 107),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u38 Z1928 38),Z6335,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2947 113),(R Z7489 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩,⟨⟨(R Z939 u20 20),(R (R Z5580 u26 26) u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u106 Z2179 106),Z6580,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3224,(R Z7829 u104 104),Z3224,Z3224⟩,(R Z4303 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4813 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),(R Z6028 u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2572 113),(R (R Z6866 u68 68) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3501⟩,⟨⟨(R u65 Z450 65),(R Z5007 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1644 94),Z6184,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2806,(R Z7155 u104 104),Z2806,Z2806⟩,Z3703⟩,⟨⟨(R u15 Z737 15),(R (R Z5410 u86 86) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1944 38),(R Z6380 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3024 63),(R (R Z7539 u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),(R Z5685 u124 124),(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,⟨Z2343,Z6620,Z2343,Z2343⟩,(R u127 Z3255 127),(R (R (R Z4406 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4538 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z5853 u107 107) u112 112),Z1088,Z1088⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z4890 u107 107) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1394,Z6071,Z1394,Z1394⟩,⟨(R u113 Z2635 113),Z6943,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨Z579,(R Z5144 u112 112),Z579,Z579⟩,⟨(R Z1786 u36 36),Z6230,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2866,(R Z7250 u104 104),Z2866,Z2866⟩,Z3765⟩,⟨⟨(R u15 Z762 15),(R (R Z5495 u107 107) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2040,Z6472,Z2040,Z2040⟩,⟨(R u127 Z3151 127),(R Z7660 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4694 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1168,Z5947,Z1168,Z1168⟩,⟨(R u113 Z2525 113),(R Z6723 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3393⟩,⟨⟨Z366,(R (R Z4939 u76 76) u86 86),Z366,Z366⟩,⟨(R u94 Z1481 94),Z6100,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2705 49),(R Z6994 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3619⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1886,Z6284,Z1886,Z1886⟩,⟨(R (R Z2911 u88 88) u104 104),Z7395,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5540 u26 26) u90 90) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6558,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z3201 u30 30),Z7764,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R (R (R Z4260 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4788 u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1202,(R Z5996 u68 68),Z1202,Z1202⟩,⟨(R u49 Z2544 49),(R Z6791 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3460⟩,⟨⟨(R u1 Z414 1),(R Z4965 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2767 38),(R Z7039 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3675⟩,⟨⟨(R u94 Z711 94),(R (R Z5367 u86 86) u107 107),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u38 Z1932 38),(R Z6350 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2956 113),(R (R Z7505 u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩,⟨⟨(R u84 Z949 84),(R (R (R Z5584 u26 26) u90 90) u124 124),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2203,Z6595,Z2203,Z2203⟩,(R u63 Z3238 63),(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4820 u26 26) u90 90) u107 107),Z247,Z247⟩,⟨Z1364,Z6035,Z1364,Z1364⟩,⟨(R u113 Z2576 113),(R Z6887 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3517⟩,⟨⟨Z460,(R (R Z5032 u76 76) u112 112),Z460,Z460⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),Z7190,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩,⟨⟨(R u79 Z744 79),(R (R Z5414 u86 86) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,(R Z6390 u88 88),Z1989,Z1989⟩,⟨(R u127 Z3062 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4002⟩,⟨⟨Z1025,(R Z5728 u112 112),Z1025,Z1025⟩,⟨Z2348,Z6628,Z2348,Z2348⟩,(R u127 Z3259 127),(R (R Z4411 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4420 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1070 u86 86),Z5744,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2357 38),(R Z6642 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3265 63)⟩,⟨⟨Z275,(R (R Z4825 u26 26) u90 90),Z275,Z275⟩,⟨Z1375,(R Z6046 u88 88),Z1375,Z1375⟩,⟨(R u49 Z2596 49),Z6904,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3538⟩,⟨⟨(R u106 Z503 106),(R (R Z5051 u76 76) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6208 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),(R Z7205 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3737⟩,⟨⟨(R u79 Z749 79),(R (R Z5419 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2015,(R Z6398 u88 88),Z2015,Z2015⟩,⟨Z3086,(R Z7555 u88 88),Z3086,Z3086⟩,(R Z4028 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4548 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),Z5867,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6696,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u79 Z334 79),(R Z4898 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6080,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2658,(R (R Z6952 u88 88) u104 104),Z2658,Z2658⟩,Z3589⟩,⟨⟨(R u15 Z619 15),(R Z5180 u107 107),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1798 100),(R Z6240 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2878,(R Z7275 u104 104),Z2878,Z2878⟩,Z3794⟩,⟨⟨(R u15 Z767 15),(R (R Z5513 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2055 u36 36),Z6536,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3163 127),(R Z7672 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4136 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1180 u88 88),(R Z5963 u68 68),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2530 113),(R Z6730 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3417⟩,⟨⟨Z377,(R (R (R Z4948 u76 76) u86 86) u112 112),Z377,Z377⟩,⟨(R u94 Z1530 94),Z6112,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2727 113),Z7012,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩,⟨⟨Z671,(R (R (R Z5335 u26 26) u86 86) u90 90),Z671,Z671⟩,⟨(R Z1919 u102 102),(R Z6296 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),(R Z7409 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩,⟨⟨(R Z887 u20 20),(R (R Z5565 u26 26) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z2171 106),Z6564,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3214,(R Z7780 u104 104),Z3214,Z3214⟩,(R Z4272 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4797 u86 86) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1259 u26 26),(R Z6008 u68 68),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2549 49),(R (R Z6804 u68 68) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6167,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2790,(R Z7085 u88 88),Z2790,Z2790⟩,Z3689⟩,⟨⟨Z719,(R Z5394 u86 86),Z719,Z719⟩,⟨(R u38 Z1937 38),(R Z6364 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2986 u42 42),(R (R Z7524 u88 88) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3885⟩,⟨⟨Z969,(R Z5604 u112 112),Z969,Z969⟩,⟨Z2300,(R Z6604 u104 104),Z2300,Z2300⟩,(R u127 Z3248 127),(R (R Z4372 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4498 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1075,(R Z5750 u124 124),Z1075,Z1075⟩,⟨Z2364,(R Z6652 u104 104),Z2364,Z2364⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4851,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1382,Z6054,Z1382,Z1382⟩,⟨(R u113 Z2621 113),Z6914,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3547⟩,⟨⟨(R u15 Z531 15),(R (R Z5082 u86 86) u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6219,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2847 127),(R Z7213 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩,⟨⟨(R u79 Z754 79),(R (R Z5428 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2028 u104 104),Z6416,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3125 63),(R Z7614 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4039⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4634 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1130,(R (R Z5871 u112 112) u124 124),Z1130,Z1130⟩,⟨(R Z2477 u44 44),Z6704,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3328⟩,⟨⟨(R u79 Z343 79),Z4902,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1466,Z6091,Z1466,Z1466⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z6958 u88 88),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3596⟩,⟨⟨(R u15 Z633 15),(R Z5189 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6256,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2886,Z7292,Z2886,Z2886⟩,Z3823⟩,⟨⟨(R u79 Z792 79),(R (R Z5520 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2105 u42 42),(R Z6542 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3175,(R Z7741 u104 104),Z3175,Z3175⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4748 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,(R (R Z5974 u68 68) u88 88),Z1186,Z1186⟩,⟨(R u113 Z2535 113),(R Z6752 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3434⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z4952 u26 26) u76 76) u90 90),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6124,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2738 113),(R Z7019 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5339 u26 26) u86 86) u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1925 38),Z6312,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2940 113),(R Z7471 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3864⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5577 u26 26) u90 90) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6571,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u94 Z3221 94),Z7813,(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4809 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1282 u90 90),(R Z6023 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2569 113),(R Z6845 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3496⟩,⟨⟨(R u65 Z446 65),(R Z4991 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1629 u30 30),Z6176,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7138 u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3696⟩,⟨⟨(R u15 Z732 15),(R (R Z5405 u86 86) u107 107),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1941 38),(R (R Z6373 u88 88) u104 104),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u106 Z3008 106),(R Z7530 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z3986 u86 86)⟩,⟨⟨(R u84 Z1011 84),(R Z5647 u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2319,Z6616,Z2319,Z2319⟩,(R u127 Z3252 127),(R (R Z4390 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4530 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z5828 u112 112),Z1082,Z1082⟩,⟨Z2384,Z6667,Z2384,Z2384⟩,(R u63 Z3273 63)⟩,⟨⟨Z300,(R Z4857 u124 124),Z300,Z300⟩,⟨Z1390,Z6064,Z1390,Z1390⟩,⟨(R u113 Z2632 113),(R Z6932 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3559⟩,⟨⟨Z567,(R (R Z5112 u26 26) u90 90),Z567,Z567⟩,⟨Z1782,Z6226,Z1782,Z1782⟩,⟨Z2855,Z7229,Z2855,Z2855⟩,Z3762⟩,⟨⟨(R u15 Z759 15),Z5461,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z2034 38),Z6456,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3137 63),Z7650,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4678 u107 107) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1154,(R Z5898 u88 88),Z1154,Z1154⟩,⟨(R u49 Z2511 49),Z6712,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3357⟩,⟨⟨Z353,(R Z4918 u76 76),Z353,Z353⟩,⟨(R u94 Z1478 94),Z6096,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6978,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3616⟩,⟨⟨(R u79 Z647 79),(R Z5324 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1873 38),Z6272,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7355 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5536 u26 26) u90 90) u107 107),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2116 106),Z6548,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3194,(R Z7751 u104 104),Z3194,Z3194⟩,(R (R (R Z4257 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨Z152,(R Z4784 u86 86),Z152,Z152⟩,⟨Z1196,(R Z5991 u68 68),Z1196,Z1196⟩,⟨Z2541,(R Z6777 u68 68),Z2541,Z2541⟩,Z3455⟩,⟨⟨Z406,(R (R Z4962 u76 76) u112 112),Z406,Z406⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6139,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2745 113),Z7034,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩,⟨⟨(R u94 Z705 94),(R Z5349 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u38 Z1929 38),Z6336,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2952 113),(R Z7491 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5581 u26 26) u90 90) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2180 106),Z6587,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3232 63),(R Z7830 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4304 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4814 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,Z6030,Z1287,Z1287⟩,⟨(R u113 Z2573 113),(R (R Z6867 u68 68) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3503⟩,⟨⟨(R u65 Z452 65),(R (R Z5008 u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1645 94),Z6186,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u63 Z2808 63),(R Z7156 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3704⟩,⟨⟨(R u15 Z741 15),(R Z5411 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1948 38),(R Z6386 u88 88),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z3025 63),(R Z7540 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z3995 u26 26) u90 90)⟩,⟨⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),(R (R Z5694 u107 107) u112 112),(R (R u84 (R Z1021 u68 68) 84) u88 88),(R (R u84 (R Z1021 u68 68) 84) u88 88)⟩,⟨Z2344,Z6623,Z2344,Z2344⟩,(R u127 Z3256 127),(R (R (R Z4408 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4540 u112 112),Z35,Z35⟩,⟨Z1089,(R (R Z5857 u107 107) u112 112),Z1089,Z1089⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6690,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z318 15),(R Z4891 u107 107),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1400,Z6072,Z1400,Z1400⟩,⟨(R u113 Z2636 113),Z6944,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨Z586,Z5145,Z586,Z586⟩,⟨(R Z1787 u36 36),Z6231,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2871,Z7254,Z2871,Z2871⟩,Z3767⟩,⟨⟨(R u15 Z763 15),Z5502,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z2044 38),Z6480,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3152 127),Z7665,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4706,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1171,(R Z5954 u68 68),Z1171,Z1171⟩,⟨(R u113 Z2526 113),(R (R Z6724 u68 68) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨Z369,(R (R Z4941 u76 76) u86 86),Z369,Z369⟩,⟨(R u94 Z1482 94),Z6102,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2706 49),Z6997,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1891,Z6286,Z1891,Z1891⟩,⟨Z2912,(R Z7399 u88 88),Z2912,Z2912⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5561 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6559,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3203 u30 30),Z7766,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4791 u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1203 u20 20),(R Z5998 u68 68),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u49 Z2545 49),(R (R Z6796 u68 68) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3463⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6148,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2768,(R Z7046 u104 104),Z2768,Z2768⟩,Z3680⟩,⟨⟨(R u94 Z714 94),(R (R Z5369 u86 86) u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u38 Z1933 38),(R Z6354 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2958 113),(R Z7508 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩,⟨⟨(R u84 Z950 84),(R (R Z5585 u26 26) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2204,Z6596,Z2204,Z2204⟩,(R u63 Z3239 63),(R (R Z4316 u26 26) u90 90)⟩⟩,⟨⟨⟨Z261,(R (R Z4821 u26 26) u90 90),Z261,Z261⟩,⟨Z1366,Z6036,Z1366,Z1366⟩,⟨(R u113 Z2577 113),(R Z6894 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3527⟩,⟨⟨Z470,(R Z5033 u76 76),Z470,Z470⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6199,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2820 63),(R Z7195 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3721⟩,⟨⟨(R u79 Z745 79),(R (R Z5415 u86 86) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1990,(R Z6391 u88 88),Z1990,Z1990⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7548 u88 88) u104 104),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z4006⟩,⟨⟨Z1046,Z5729,Z1046,Z1046⟩,⟨(R u38 Z2350 38),(R Z6630 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3260 127),(R (R Z4412 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22934 ok22934)
