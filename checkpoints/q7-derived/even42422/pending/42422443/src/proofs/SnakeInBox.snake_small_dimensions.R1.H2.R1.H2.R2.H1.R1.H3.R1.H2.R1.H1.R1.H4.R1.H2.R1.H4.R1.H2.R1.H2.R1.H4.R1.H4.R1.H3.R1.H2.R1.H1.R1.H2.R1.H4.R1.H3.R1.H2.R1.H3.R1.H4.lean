import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s12418 : Store4 := (node (node (node (node (node (lf 1138821) (lf 12953526425) (lf 3350935) (lf 927847083871420480)) (node (lf 1220755) (lf 6241689613) (lf 6420223621556246741008) (lf 666609716033650700)) (node (lf 1269911) (lf 68725718556701) (lf 9150404799263056248856) (lf 111055640854564)) (node (lf 26941189349391) (lf 68727329235005) (lf 837761897184313384) (lf 101162854940728))) (node (node (lf 1384581) (lf 1548349) (lf 3211609) (lf 1117005965339525198)) (node (lf 14295408773) (lf 62128917192721) (lf 8264925050528321617936) (lf 76972793659404)) (node (lf 10805813393) (lf 1843297) (lf 8265105198911463276568) (lf 111056043720740)) (node (lf 62125695639569) (lf 1958079) (lf 954855487496159272) (lf 111057654333508))) (node (node (lf 1155085) (lf 516155) (lf 3539313) (lf 860268902083624972)) (node (lf 12416393365) (lf 7852433429) (lf 864770300809052176) (lf 990868890010124300)) (node (lf 30239724216359) (lf 7584210991) (lf 7084333436405832597532) (lf 909818391173873702)) (node (lf 12349489300) (lf 3219847) (lf 7822284274044454305838) (lf 12349489300))) (node (node (lf 11745222795) (lf 1761487) (lf 3539327) (lf 12818448420)) (node (lf 85835946946058649289785356) (lf 8120967193) (lf 702645112269930520) (lf 81370840334356)) (node (lf 57728186064937) (lf 2039929) (lf 954848891231698972) (lf 7785185328)) (node (lf 35737953558569) (lf 3195173) (lf 9150593966940080570422) (lf 35737953558569)))) (node (node (node (lf 1409392645) (lf 16711622809) (lf 3506497) (lf 9150539929242110165056)) (node (lf 1220629) (lf 16040714443) (lf 7822176171160722800656) (lf 828739301008506892)) (node (lf 1318945) (lf 1008927827197329564) (lf 7822284261949826400280) (lf 7785021476)) (node (lf 855780147877691534) (lf 14020102025498824769596) (lf 7822284270745919422504) (lf 990893079265935416))) (node (node (lf 92369178460292) (lf 68723839311901) (lf 3375457) (lf 1008922872280514644)) (node (lf 10268893331) (lf 14698586259) (lf 7084369458605781860368) (lf 7453313345080875483148)) (node (lf 15100813465) (lf 123709958095008) (lf 1008889886931681304) (lf 6979977252)) (node (lf 11289920813158002606098) (lf 8658067569) (lf 963862686750916648) (lf 7785283652))) (node (node (lf 9731940491) (lf 1564855) (lf 3252619) (lf 105012756250636)) (node (lf 6107144219) (lf 64327135043605) (lf 927820695592353808) (lf 76973599424524)) (node (lf 12215189671) (lf 62129454063665) (lf 9150404801462079504412) (lf 93466273546282)) (node (lf 31339772796967) (lf 3522833) (lf 9150449847353957941294) (lf 31339772796967))) (node (node (lf 44533509398541) (lf 13826089098) (lf 6715299469142098378768) (lf 105014501081126)) (node (lf 121506840682645) (lf 104576584825608357357895706) (lf 6862945483724127797272) (lf 990873288862040084)) (node (lf 10994736874783047434250) (lf 8121131065) (lf 1116978477817331740) (lf 7785283632)) (node (lf 66524279136297) (lf 3162411) (lf 864793390553235514) (lf 66524279136297)))) (node (node (node (lf 4630683653) (lf 94905178124558541550665770) (lf 3293509) (lf 1008911877164236864)) (node (lf 10268876947) (lf 7583965263) (lf 9150341744470226436112) (lf 76972793561100)) (node (lf 6509830173) (lf 794719) (lf 864774699660869656) (lf 101162854842404)) (node (lf 35737416622121) (lf 2105591) (lf 864783494948585512) (lf 103359462277180))) (node (node (lf 10403029131) (lf 12685107357) (lf 3514795) (lf 116556554960980)) (node (lf 14429905047) (lf 14631469202) (lf 837748703044780048) (lf 828739305035202572)) (node (lf 8265006124671490523280) (lf 7047274535) (lf 1116976278794076184) (lf 828753594659766310)) (node (lf 12550824083) (lf 8658034785) (lf 1116985074618597416) (lf 111058459689034))) (node (node (lf 702640716170477700) (lf 96718788228421268288176160) (lf 3375485) (lf 105014769303588)) (node (lf 12550643867) (lf 8120885333) (lf 1008885488885170192) (lf 81368424251412)) (node (lf 31338833174565) (lf 68727597867093) (lf 837755300919853084) (lf 101162049536048)) (node (lf 93696104730989123407757334) (lf 3375389) (lf 963865985285799982) (lf 93696104730989123407757334))) (node (node (lf 10805715085) (lf 6241787979) (lf 684626316519211024) (lf 6375899184)) (node (lf 8117414155484147122316) (lf 6510321755) (lf 8264898033328603856920) (lf 909818389160312868)) (node (lf 12550758539) (lf 16712122552) (lf 783718701655769128) (lf 990889780731052082)) (node (lf 66524816023577) (lf 3359031) (lf 954865383906115642) (lf 66524816023577)))) (node (node (node (lf 10000375941) (lf 9224227824150620029098) (lf 3408207) (lf 1116998269026631744)) (node (lf 10537345173) (lf 62127843434513) (lf 7084333429808762830864) (lf 828739301008605196)) (node (lf 4362346513) (lf 1843423) (lf 7896161310237346398232) (lf 103361072824356)) (node (lf 62126769446959) (lf 2056431) (lf 8265069178910537269288) (lf 990895279899902012))) (node (node (lf 13624270987) (lf 12953559197) (lf 3408241) (lf 1117015860944175200)) (node (lf 10330428900450345598996) (lf 7852499029) (lf 7822284257551779889168) (lf 990868890010025996)) (node (lf 417827) (lf 1621361844068098088) (lf 7822176177757792567324) (lf 909818389160558630)) (node (lf 12685041813) (lf 8657838145) (lf 819750797209681966) (lf 7785480272))) (node (node (lf 5301985295) (lf 1153027620231151776) (lf 3539325) (lf 12818350116)) (node (lf 12550627467) (lf 8120885273) (lf 6198808653873847435288) (lf 828743700665794580)) (node (lf 57728185999399) (lf 8121147447) (lf 9150449837458353291292) (lf 111055641018416)) (node (lf 9076653869361651925142) (lf 3522845) (lf 7822284278442500816950) (lf 9076653869361651925142))) (node (node (lf 3422773267) (lf 6241738765) (lf 7084252365015470014480) (lf 111058459811914)) (node (lf 1319067) (lf 8389402717) (lf 7084333434206809341976) (lf 97859890708516)) (node (lf 1400973) (lf 8389615707) (lf 7822239234749645635624) (lf 909828284765208632)) (node (lf 12416639129) (lf 3359035) (lf 102262903799866) (lf 12416639129))))) (node (node (node (node (lf 1204357) (lf 16711688377) (lf 3375425) (lf 927847084676726848)) (node (lf 1237139) (lf 1495245659191148556) (lf 6862945479326081286160) (lf 666609717644263436)) (node (lf 1269903) (lf 8389369885) (lf 7084387477402337886232) (lf 5369102372)) (node (lf 61026184060967) (lf 14020102025499227619420) (lf 9150422822457658785832) (lf 909828285167910968))) (node (node (lf 1253521) (lf 35738222026781) (lf 3391835) (lf 8265105231896812109908)) (node (lf 7822122132367603810436) (lf 12396716473473078771728) (lf 783705507516235792) (lf 76973598965772)) (node (lf 12953329821) (lf 6510321745) (lf 963853890657894424) (lf 111057654333476)) (node (lf 62126769446929) (lf 9445859000902036996286) (lf 9150539916047970631720) (lf 111058459639876))) (node (node (lf 1946296333) (lf 516151) (lf 3178869) (lf 105012755988492)) (node (lf 12416458905) (lf 64327672045637) (lf 9150449830861283524624) (lf 76972793921548)) (node (lf 100617059377319) (lf 7449731119) (lf 7600842270470639566876) (lf 91266445082662)) (node (lf 12617924756) (lf 3260685) (lf 7896071250339426730030) (lf 12617924756))) (node (node (lf 13892968591) (lf 1753294) (lf 5756068777307456864272) (lf 120959097602084)) (node (lf 85837127663781805736280084) (lf 1549304248956272724) (lf 9150287705672744402968) (lf 990873288056635412)) (node (lf 12416524455) (lf 8658034805) (lf 9150593952646429409308) (lf 111056043720752)) (node (lf 35737953558553) (lf 3227941) (lf 1116992771199991862) (lf 35737953558553)))) (node (node (node (lf 2483134469) (lf 106115288604825) (lf 3522881) (lf 954868682440998976)) (node (lf 46731190542357) (lf 16040714383) (lf 8043537100045640073232) (lf 76970377641996)) (node (lf 2214830105) (lf 123160135155868) (lf 8265006119719660945432) (lf 909828284765110308)) (node (lf 1071961176664260774) (lf 1056891) (lf 7896071247040891846696) (lf 101162049732664))) (node (node (lf 1138699) (lf 12953559227) (lf 3408225) (lf 9150593983432754987092)) (node (lf 12282175639) (lf 14698602643) (lf 819734304535265296) (lf 828739302619283468)) (node (lf 12953329809) (lf 1153045214564941984) (lf 9150593950447406153752) (lf 7785283620)) (node (lf 11289920815357025861650) (lf 8658067553) (lf 981877085260431400) (lf 120953259130948))) (node (node (lf 10537246859) (lf 1564847) (lf 3449251) (lf 76972794044428)) (node (lf 6107389979) (lf 14832803989) (lf 954842293356625936) (lf 81367081975828)) (node (lf 12215238823) (lf 13577380161132323209296) (lf 7822257242551085383708) (lf 97861098684464)) (node (lf 65424767508531) (lf 3326229) (lf 864786794288775214) (lf 65424767508531))) (node (node (lf 10035389081661512728588) (lf 14631395466) (lf 7084234350616960499728) (lf 909832139229970470)) (node (lf 121506572181645) (lf 14832853195) (lf 7084306412609045069848) (lf 91262686642212)) (node (lf 10994736881380117200906) (lf 8121032761) (lf 7084333443002902364200) (lf 120954064437296)) (node (lf 66524279136281) (lf 3244331) (lf 9150449853951027707962) (lf 66524279136281)))) (node (node (node (lf 4630814725) (lf 94905178124558541550665754) (lf 3342661) (lf 9150593972437638709312)) (node (lf 10537312403) (lf 5436465169) (lf 756683910557270032) (lf 76973598867468)) (node (lf 2214797329) (lf 778331) (lf 927825093638864920) (lf 909830483788398628)) (node (lf 26941189333009) (lf 2105583) (lf 9150449844055423057960) (lf 990895278289092668))) (node (node (lf 11476770955) (lf 12685107357) (lf 3539297) (lf 9150593984532266614870)) (node (lf 963870386017198226) (lf 14631485586) (lf 9150422809263519252496) (lf 846753701128798220)) (node (lf 303139) (lf 66528037642281) (lf 6420223628153316507676) (lf 91264028901414)) (node (lf 102266796662930) (lf 8658034753) (lf 92367299149864) (lf 111058459885642))) (node (node (lf 1171471) (lf 96718788228421268019740704) (lf 3391869) (lf 105015306240036)) (node (lf 14698127515) (lf 5839167513) (lf 1116971880479064080) (lf 81369229557780)) (node (lf 57727112241189) (lf 1675405039932162132) (lf 7600923335263932383260) (lf 101162854842416)) (node (lf 101717107957927) (lf 3391773) (lf 1008901981559586862) (lf 101717107957927))) (node (node (lf 87970662170764) (lf 5436432397) (lf 6198808649475800924176) (lf 6980100164)) (node (lf 8117414157133615890572) (lf 53332555816989) (lf 756688307798474776) (lf 91264834125860)) (node (lf 102816082649227) (lf 140754200477880) (lf 9150368779262130241576) (lf 8117414170323392626744)) (node (lf 66524279021593) (lf 3408183) (lf 9150593969139103825978) (lf 66524279021593)))) (node (node (node (lf 11342585989) (lf 9224227824150620029082) (lf 3457359) (lf 954876378217087054)) (node (lf 14295441557) (lf 7584096337) (lf 7600842263873569800208) (lf 76970377740300)) (node (lf 6509830161) (lf 1827035) (lf 8265096191712208519192) (lf 111055641018404)) (node (lf 62125695688721) (lf 2023663) (lf 927833889731887144) (lf 103361878491196))) (node (node (lf 11476885643) (lf 1548445) (lf 3457393) (lf 1117015861212676192)) (node (lf 10268893333) (lf 6241820693) (lf 7896071233846752313360) (lf 76973599129612)) (node (lf 160531382312994) (lf 7181262891) (lf 756690506821730332) (lf 91264834371622)) (node (lf 12685090965) (lf 17249018081) (lf 7084387489496965791790) (lf 120954064535644))) (node (node (lf 9731956875) (lf 1153027620231119008) (lf 3359103) (lf 6375899172)) (node (lf 14698111115) (lf 8120967253) (lf 6715317487938654404632) (lf 846758098370002964)) (node (lf 31339370061861) (lf 16712130775) (lf 9150512887853136592924) (lf 5369266224)) (node (lf 9076653869361651826838) (lf 3440927) (lf 864791191529979958) (lf 9076653869361651826838))) (node (node (lf 10134659219) (lf 6241787973) (lf 702640714223419408) (lf 120953259155548)) (node (lf 1319063) (lf 6510321693) (lf 783709905562746904) (lf 101158828245028)) (node (lf 1548429) (lf 8389615675) (lf 819747498674798632) (lf 101160439021624)) (node (lf 16711622839) (lf 3391803) (lf 1116994970491748410) (lf 16711622839))))) (node (node (node (node (lf 1204363) (lf 12416524441) (lf 3408193) (lf 8265096213702441074752)) (node (lf 1269907) (lf 100949364644900102929465358) (lf 7084306408210998558736) (lf 747674506507878412)) (node (lf 1237135) (lf 123709890978005) (lf 837753101091291160) (lf 120952453464100)) (node (lf 25841409253391) (lf 14020102025499227422780) (lf 837761897989619752) (lf 8117477220718175928376))) (node (node (lf 1384593) (lf 68723839311931) (lf 3490139) (lf 963886876006727764)) (node (lf 1237015) (lf 14698602709) (lf 9150368766067990708240) (lf 801717704855011340)) (node (lf 15100813469) (lf 106390194929471084095471648) (lf 9150548914451132366872) (lf 111058459639844)) (node (lf 1466419) (lf 2105473) (lf 954855488301465640) (lf 120952453726276))) (node (node (lf 9887580933094851559428) (lf 1581247) (lf 3277173) (lf 76972189581324)) (node (lf 828750302635278484) (lf 51132995510293) (lf 864770301614358544) (lf 76973599227916)) (node (lf 100067236446375) (lf 16040714415) (lf 783712104586002460) (lf 990883184466690086)) (node (lf 12617973908) (lf 3457297) (lf 8265006131814288850990) (lf 12617973908))) (node (node (lf 1187857) (lf 6107553867) (lf 6198790635077291409424) (lf 120952655151140)) (node (lf 85837127663781805736280076) (lf 12765696389844770185290) (lf 6420223625954293252120) (lf 81370840432660)) (node (lf 12349415590) (lf 8121131113) (lf 1116978477548830748) (lf 120952453726256)) (node (lf 66524816023607) (lf 3260709) (lf 7600923351756606799930) (lf 66524816023607)))) (node (node (node (lf 4630618117) (lf 9150449853405433495704) (lf 3547567) (lf 963875880890449984)) (node (lf 10182981044251920580612) (lf 1071978770998050958) (lf 8264898028930557345808) (lf 909804095509135372)) (node (lf 2214830097) (lf 121510666338460) (lf 864774698855563288) (lf 101160438923300)) (node (lf 1071961176664260750) (lf 115457138689183988937637950) (lf 8043645199630836695080) (lf 101162855039032))) (node (node (lf 5033517067) (lf 106115557187741) (lf 3473761) (lf 1008922873085821012)) (node (lf 12282159251) (lf 14631485652) (lf 9150404794865009737744) (lf 8117396131735627300876)) (node (lf 15100813457) (lf 140752589668512) (lf 1116976278525575192) (lf 120953259130916)) (node (lf 12550856883) (lf 8658067521) (lf 1008898683024703528) (lf 7785480260))) (node (node (lf 9731940485) (lf 1581121) (lf 3187075) (lf 76973599350796)) (node (lf 10537361555) (lf 14765695124) (lf 963849492611383312) (lf 81369229459476)) (node (lf 1384489) (lf 13577380161132323012656) (lf 837755300114546716) (lf 101159633616944)) (node (lf 30239992635415) (lf 3424537) (lf 927837189072076846) (lf 30239992635415))) (node (node (lf 82209907429036952849072140) (lf 119860593516682) (lf 684626315713904656) (lf 105014501179430)) (node (lf 6936696433977169445004) (lf 9224371956933029609626) (lf 7600815246673852039192) (lf 828753594659684388)) (node (lf 12550791339) (lf 17181909238) (lf 7895990182247599030312) (lf 7785480240)) (node (lf 35737953443865) (lf 3162419) (lf 9150512904345811009594) (lf 35737953443865)))) (node (node (node (lf 1155205) (lf 94905178124558541550600218) (lf 3490125) (lf 1116998268758130752)) (node (lf 14295408787) (lf 62128917192783) (lf 6715398548333900709904) (lf 747674508521160716)) (node (lf 4362346521) (lf 778327) (lf 9150512885654113337368) (lf 103359462211620)) (node (lf 62125695688745) (lf 2105535) (lf 864783495753891880) (lf 103361072889916))) (node (node (lf 13624254603) (lf 1581245) (lf 3211625) (lf 9150593986731289870426)) (node (lf 1253401) (lf 1744981) (lf 837748703850086416) (lf 909804095509397516)) (node (lf 319523) (lf 1621357445551800360) (lf 6862945485923151052828) (lf 91266444820518)) (node (lf 12685090995) (lf 8657969249) (lf 1116985074887098408) (lf 120953259130960))) (node (node (lf 3154255887) (lf 869299194305118368) (lf 3416479) (lf 105015708942372)) (node (lf 12550627475) (lf 8120967255) (lf 79173159616528) (lf 990873288056373268)) (node (lf 31339370061863) (lf 1675407238955417684) (lf 7822284264148849655836) (lf 103358656905264)) (node (lf 100617327796375) (lf 3440925) (lf 1116988373153480750) (lf 100617327796375))) (node (node (lf 1204243) (lf 6241738821) (lf 6420169578360718196752) (lf 7785406532)) (node (lf 221199) (lf 8389369947) (lf 9150341748868272947224) (lf 990883183660941348)) (node (lf 102266259726474) (lf 17181909176) (lf 783718702461075496) (lf 846777891995222072)) (node (lf 12953526455) (lf 3506487) (lf 1008908579434659898) (lf 12953526455)))) (node (node (node (lf 1187973) (lf 9224227824150619963546) (lf 3490127) (lf 1008919573745631310)) (node (lf 10537312389) (lf 6510223377) (lf 7822203192758487072784) (lf 909804095509233676)) (node (lf 6510092321) (lf 1827031) (lf 954846691403137048) (lf 5369266212)) (node (lf 35737416572945) (lf 2023615) (lf 9150512894450206359592) (lf 111056043720772))) (node (node (lf 13624500363) (lf 1564735) (lf 3482023) (lf 136347764326512)) (node (lf 12416393367) (lf 7852433477) (lf 8043645186436697161744) (lf 909804095912099852)) (node (lf 1315073083908046852) (lf 1957999) (lf 9150341751067296202780) (lf 91266444984358)) (node (lf 103366442500244) (lf 17249018049) (lf 7822257252446690033710) (lf 103366442500244))) (node (node (lf 11745239183) (lf 565315) (lf 3383707) (lf 111063492804644)) (node (lf 14698373275) (lf 6510256153) (lf 7084252369413516525592) (lf 846758101591228436)) (node (lf 57727649128485) (lf 16712130743) (lf 8265096193911231774748) (lf 120952453627952)) (node (lf 9076653868811560468630) (lf 3490079) (lf 9150449851752004452406) (lf 9076653868811560468630))) (node (node (lf 10403094675) (lf 5436383245) (lf 9150287701274697891856) (lf 120954064461916)) (node (lf 1319055) (lf 68725987057693) (lf 7084369463003828371480) (lf 103358119936036)) (node (lf 12617859212) (lf 8255135803) (lf 9150404808059149271080) (lf 990893079265837112)) (node (lf 136901614297241) (lf 3506491) (lf 7822347334334842257472) (lf 136901614297241))))) (node (node (node (node (lf 9799024772) (lf 16711622825) (lf 3473729) (lf 954868681635692608)) (node (lf 1466515) (lf 12322920488879407095822) (lf 7600815242275805528080) (lf 76969035464716)) (node (lf 8191210140627507527822) (lf 123709890977949) (lf 9150422813661565763608) (lf 6979715108)) (node (lf 131403384971431) (lf 14020088513050675216444) (lf 7600923341861002149928) (lf 909828286778523704))) (node (node (lf 1384601) (lf 68723570860061) (lf 3318163) (lf 9150548947436481200212)) (node (lf 3691192343) (lf 14430150803) (lf 783705508321542160) (lf 828739301813977100)) (node (lf 12953329817) (lf 140752589668572) (lf 9150566928849641881624) (lf 120952453726244)) (node (lf 11289920815357227327522) (lf 8658067577) (lf 8265105207707556298792) (lf 6979977284))) (node (node (lf 86321394720907) (lf 1564859) (lf 3309941) (lf 860278797688422412)) (node (lf 3959660571) (lf 64327672045589) (lf 8265069165716397735952) (lf 990868890815528972)) (node (lf 11678318759) (lf 16040706222) (lf 7084369465202851627036) (lf 93465468239914)) (node (lf 1499191) (lf 3490065) (lf 864786793483468846) (lf 1499191))) (node (node (lf 26939175854093) (lf 14631420107) (lf 6420151563962208682000) (lf 12818743332)) (node (lf 121506572230805) (lf 12765696389844770185242) (lf 6715371531134182948888) (lf 81371645739028)) (node (lf 1400875) (lf 66528306077753) (lf 85770229383196) (lf 6979977264)) (node (lf 31339772715033) (lf 3326245) (lf 7822284280641524072506) (lf 31339772715033)))) (node (node (node (lf 2483200005) (lf 33539064487979) (lf 3195205) (lf 981890279399964736)) (node (lf 86321931657363) (lf 6510223439) (lf 756683909751963664) (lf 76971182948364)) (node (lf 4362346525) (lf 123160135106716) (lf 9150449835259330035736) (lf 101162049536036)) (node (lf 1071961176664227982) (lf 2105595) (lf 8265006128515753967656) (lf 990893080071340088))) (node (node (lf 9597722763) (lf 1548475) (lf 3490145) (lf 1117009263874408532)) (node (lf 14429642899) (lf 14363033746) (lf 7084387473004291375120) (lf 828739304229896204)) (node (lf 15101075617) (lf 942183) (lf 83571206127640) (lf 7785480228)) (node (lf 12282388627) (lf 8658034801) (lf 9150593959243499175976) (lf 990902974870585418))) (node (node (lf 10537279629) (lf 96718788228421268288241696) (lf 3219847) (lf 105013292859412)) (node (lf 10537361547) (lf 6510272597) (lf 981863891120898064) (lf 747678907372978196)) (node (lf 26940786663461) (lf 7852679219) (lf 9150422815860589019164) (lf 101160438923312)) (node (lf 93696104730989123407855638) (lf 3473689) (lf 954858786031042606) (lf 93696104730989123407855638))) (node (node (lf 9731956877) (lf 5436432453) (lf 9150269686876188377104) (lf 990896932522786854)) (node (lf 8117414157133615939724) (lf 1810525) (lf 7822176175558769311768) (lf 91264028819492)) (node (lf 11745452171) (lf 140754200477880) (lf 8264925063722461151272) (lf 97861904138290)) (node (lf 66524816023593) (lf 3227955) (lf 954865383100809274) (lf 66524816023593)))) (node (node (node (lf 1220741) (lf 7010609527555859234970) (lf 3359055) (lf 105561438683200)) (node (lf 86321931657349) (lf 53331750412305) (lf 6862972500923845558288) (lf 747674510937079820)) (node (lf 6509830169) (lf 778319) (lf 927825094444171288) (lf 990895278289027108)) (node (lf 35737416622097) (lf 2056439) (lf 7822347321140702724136) (lf 103361878196284))) (node (node (lf 11476787339) (lf 12953559197) (lf 3285391) (lf 1117012562677792858)) (node (lf 3825410069) (lf 6241820741) (lf 7600923328666862616592) (lf 76971183210508)) (node (lf 352291) (lf 1621361843598311464) (lf 7084306414808068325404) (lf 828753597881057318)) (node (lf 12416606357) (lf 8657969217) (lf 7084369475098456277038) (lf 120954064437328))) (node (node (lf 5301739535) (lf 1153027620231151800) (lf 3506557) (lf 105015977410596)) (node (lf 14698111123) (lf 6510272537) (lf 1116971880747565072) (lf 81371645476884)) (node (lf 57727649128487) (lf 8121147479) (lf 864776897878818844) (lf 103361878130736)) (node (lf 135801968418983) (lf 3490077) (lf 95665834033198) (lf 135801968418983))) (node (node (lf 3422724115) (lf 5033730061) (lf 6862891436130552741904) (lf 111057654505546)) (node (lf 86441664369572614215221262) (lf 6510321749) (lf 756688308603781144) (lf 91266444738596)) (node (lf 1548459) (lf 2056315) (lf 7084369471799921393704) (lf 846777892800528440)) (node (lf 12416639145) (lf 3522871) (lf 1116994970223247418) (lf 12416639145)))) (node (node (node (lf 1253509) (lf 9224227823600260169882) (lf 3244369) (lf 9150593980134220103758)) (node (lf 14295474325) (lf 7583965201) (lf 7895990169053459496976) (lf 76971183046668)) (node (lf 10805813401) (lf 1827023) (lf 9150539907251877609496) (lf 6979878948)) (node (lf 62126769446953) (lf 1958111) (lf 8265096200508301541416) (lf 990902974870536260))) (node (node (lf 7453250302387237781643) (lf 532543) (lf 3506545) (lf 12818571300)) (node (lf 10805780629) (lf 5704818709) (lf 8265006115321614434320) (lf 8117477196528920117260)) (node (lf 160531180961796) (lf 7584211023) (lf 756690507627036700) (lf 91267250290726)) (node (lf 12617973938) (lf 17248821441) (lf 837765195719196718) (lf 12617973938))) (node (node (lf 13892722831) (lf 1459212463387459588) (lf 3506559) (lf 111057050353700)) (node (lf 51129237020685) (lf 8120868889) (lf 7600761203478323494936) (lf 81369229721620)) (node (lf 57728185999397) (lf 16577650871) (lf 954848890426392604) (lf 6979878960)) (node (lf 1515577) (lf 3178789) (lf 9150539923744552026166) (lf 1515577))) (node (node (lf 12013707411) (lf 6241787917) (lf 702640715028725776) (lf 666609713886167052)) (node (lf 1564833) (lf 6241820701) (lf 819738702581776408) (lf 4563796004)) (node (lf 26941189349415) (lf 16846119099) (lf 7084387486198430908456) (lf 101162049634360)) (node (lf 12953526441) (lf 3522875) (lf 8265069192104676802624) (lf 12953526441))))))
set_option maxRecDepth 524288 in
private def p12418 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4c4094815848e09243f5c07f036517060d1819b0b8107860f085de855b0bac15647d985921f623e3c3e7027919be01981748cd719ac3e3466d807a05d2335c7eb06690cde19b813c88d311a40f2846a86a70d3c1a946698492092c0a546478cd2191c337827b0cd9191e334866d04fa09bc32388110cd5204e1f387c690230bac217435386ca0b041a9480f8386203612382491017021c0d948098102028a403c61503d6176a1f2c7c706a610dc1f243dd84820dec1ee480586f60e12173c00704be0b9a401c043021a0392400c12704a91ffe02d80068427031c1bd82128fbf0bc4132828f0f5d1f5611c82588ac704ac02e86350ac606323e2c3030c3d18d60bc831a8c4714c4283861f844e1f122bbc37b0aed17ce0568007035e07622b1c3930c3d07460f580a706b207421fdc5f30c76158c11383fa8c430b6416f862284570de41154083810a020c08341b98b0216cc3ef853a81571f5405581b901890bde17c82fb05ee158230fc23504b10fee30f86390c7618d43e5856287b7034411880ec87ab0c1c19540e181c218e21e6c3fb08090386147862080ab04341d4804300a9019e0638241021a0f540708067079a0f6a1eac3d5079b0f3405c47f7868a1fda209c37b08251ff61bc83848ff71fcc071442d85f20c0c2b1441b883610b22bbc3ab0aed1fe612f818e8fef018c0c747f587b203923f9c3d707f91f16063837b0f8a0392173c16f031908ae06482e6811f08ac047444980c611223f8c3c1081d03c607880ef002e033a3f7c017000d1fb6069830701dd094612880e50fcb0f5c20443e787ce0972047c7e502da096407c80fd0fc101ee04780ec8037006c066807b01d9108e0b38215818e0852067c0cd019e001a10ac227042910662118418866f0cdc3f5c3c107c11f8e1c9818e879303443f1405580aa0d041e447e9818e088c07247e785fa0eac10847e582da0e3c1c9821d02061f3a3f1c16d0fc31f3c1cc821c8fbf031c10ac37b0429111e1c28431888a101204bc097011e001a209c3b50862111a036c0f500d90f9e1f3841286fb0df413282e88fbb016414347db824e082c12d404d809a0124003445585da0a9418742a18542068c22a47d5815607623e9c01900a101b6128845d00d91f4602e87cf82da06323e5c3a9060603241bc8265070a118417447c5870a0f661ec84588f7b0174213457788620842273c1250f811186200845688bf0edc128445d878e102222dc05d031911561dc825106eb0dd4108444188161102229c1290f81113e09687c088970844079843e88930d140c6443d84ee1c72218c385088a10aa212c0f708950f26036834d07921102206c06103110ffe1ff8432867700643e741e789ce079a192c1a10f9508fe11f87d282d30cec0b4413f801e04fa129c23f04a50846188832483a3090c0e841ab8482084209dc133027504e609c81aa834f04e40d34313847e1ef2127c23f049d0ba618982e8850b0c5c14242e586260b92205c40d08150ffe20683fe87ef10341fb43c9881a0f2207bc43101ed0f5e21883d6882b10c420a441d88621072200c43108490f1e21883c687cf10041f3443b887a10ea20dc43d0835111622a84528847115421143fb88aa0fea1eec45d07b9105e22e841687f311741fc43f188ba0fc221bc4370889107e224841e8843113c210438d88c20e32225c45f07190f7622d838c81ef0f7407b43db87b603da109c24104250856120821485cf0c4c1734287862e0a1a223c11b0fa100b619d802c863704ac3ea418b8496062a0edc24903b5077612481dc843f091c10f4219848e086210bc247042d076612481d884af091412b4255848a0952176c31b05d90ca618c8328864f0c64193432b86320caa0fec1fd0aed10d612487c4879b112c1e641a9886a06a21e5c35304ba0f2c22347d980ee02323ebc12304b1097e030800684bb097412f457784920d7405581d88a43043c11180c701c50f6620683d889fb0b7c16d82d10a41139e27e857709d60794273457783e207ac2bb44fd83e607a40f784fc877f005c014408d84ba004404683bf04bd079e0f387d68bbb04a4062457d808611ba10dc2470435079e0f381ed03c615f20f3c59303ce17723ebc50109ea0784287479f81020ac20d4c139035117260cd85c8843b091c10e44278242013c039418f8496063a208c245024609521cbc27f04fa09cc3cf416b872e0e3c1b9402d826e00b40b543cb884e10421dfc41308020f2a097c3bf025e096221cc3a906f20bd41c2834d08a6115421c47d580ba01ca3e9c3ad049d1f4618883b505420c923e7c04b000d1f361f483de889b0c7c18e8262865b0efc1964169805a05a21f6c44d07d91f2e0ca819f09310cb618c812f0659073e12181ce8f93074c0a443d388aa0f4a12dc24504b510be01a826a86eb1024079c431085d03c607880f901e50dc61ba839106e11f1e099813e8f8b0d7c05881d88f8702fc05d81068f830c64196407d807a09a203dc07d00f6041a21ac3ed089a110a0c6c24b03190a3618f828c87d311341f443c1878210d20c4c24b03110fae22483ea878b10b421e83c4815f02bc00340ad815a001a3dfc0a9000d096612282588a4b0fe422e845084a308fc128401b8036001a167c2dd05b60b3c292413d826604f224bc1990346125a252c199034612923dec11d049d) (ReplayFast.packedGroup 6 0x6041fe83d70942038a0c0c0c706f6090419e839b042608540d28181086a076425d80a5062a0d5c212449f804a12940fb810108ee17241f8842d0112070424bc3f908a2128440241c183ee084c0d281c088ef10b41f88641047e100c1fc8213034a10d416c84ba885b125c25743f188ee11e411384ae83a30e4c2ea863b004a12942338495093e088411783f10bae10b42e885e90b8e031c0e883d1095510b60cb8545008610b21f8c11303460ebc2e884ad0086172a0e8c3f107f207440bf8214897f181410a449f804a12a40978467094a127c09782d908ba13e224fc025095204bc233849f094912a601283930baa12a224ac5b709291286181847888ef08941148476806318dc012839300621f6c22984a0806318dc012839300620bec25f403385261872018c3930baa00941c985f50c76119c0898041006210b425685d1074e172c3e285e880630e6400a8051006600c431c45c18b82173c3034641822a042c23c45d7895a065c2eb45cf832e173a24ec49d097118ee1c980250c7617d231fc78b06ca1e3231dc467093f0b6422e849e893b132c0cc849c8c7308bc10e4637804e18da253c4a7098918de1c985d50c6d16e60a581648b6f16dc0d185b88c6f009431b82e108cd0f161e282108c6f00941c985f58baa129223ac19908e9176e04382b08b6f16dc2ed45d5846a17d204cc23b013207122e8c5570a83066c2a045cb83361f142dd442d8226068c0cb81f10bae15142df8229060606a43f2842c82030e641cd822f035a040410d44ad8c2e066c2e544ab8606200a254c4a508ce0b842504495895212542554469895a11a40f881eb095112b6261846f03c612b22dbc19b0b6d0a1e1d582868b930ecc1d784c08b73065c2dc4495833212522e1c3a70c2d12fe27384a0894f129c0cc84d4897713e424fc4bb093d128625f84a089f313e40cd81970c1912fe25f81a30c7113e62e181a30ba1128625084d0897712ec0cc84cc897f18440cb85d2894b12fc2528615032e1752252c4a50b9112fe31b84d288cf12fc27c846b0332119a31cc19b0b8912fe286846d032e13ea250c4a1033212fa31bc4a5098518ce11d809301d9136e26e81e509b50f2606883c9043518be1db824e85db00ec0ba41cd839a0bb2216c3b3049d0bb6216863a839b10b40e642a985da0aa4187462989fe079428643b98772201a2efc3150bbd17fe30b8557044e17a21f7c3ef05360a442ff405980b20a1a310c031005e041a28cc2d50a31040608081d88bc70014051410585c2178a07dc0fb0209181629288048beb07fc12b45e385be18122f0c5630a1d041608280728bbf0d5c1ee423181a208c42dec1ad043516661098227018e1fea2cbc2ef05990f661ec80e28af715ec394814f0e8515ee0ae81570de50c8e0218229064502c605881dc80d7010c035455182860592294c2e10b590ee60f881e30bc50dd60fb8164839f029c0e7431387720dd4189445d84c20d1a221c0dd01aa0ac20edc0b103b50f161e2806a8843043c20dc229047d032606487f50ff9103e2c881e50af505560b081550ded0a3e2cd828f0b590f9e0f9850c85bb0f9c296862f05ba18e21f7c611051e18021f6c50f0c260b7430443d580c20f521f5c4c9051e13421f3c3e70a520b6c28e43e785c20b7c314437387260e6c1b943d5806606221e5c39307360db21e4c1b701d90e7602e81888703048407642f380220b241a783ca815707e40554055853e0152129c4fd04a5083e179820e86fb08cc1e440cb81960df2150c11b0541084e113821286df04941ea4355824a1fb20b4c1110fcd04de09b816886270ee4189432b81f2040c03943238526015c08c823f08ba01aa18fc2eb04d503c609080f085f7048c3ea41cf86b2073a178c16d03090a1e108841b050d0b4e0928328859f0c7c02f810684db047408a852a84a70b3c29582cf05a618ca128c05705320cfc143423d825a01ca104c2090189083e064811101c906a608787e8827f165c2cf82950b4101de03b834f03520d4a099c133027e1f340b44205852216620e6c2f10c6d07261708620834f00f4136410d8842103a036c303053e010c08683a90452068c0368250830b0dfc06e821c82831fc419a413982e2036410b413585d61e7a03cc17b038500b6407802d02f61922016c80f005a05ec03c864081ff00140ba4079857e01e207bc10f04a101e60098647026a0f9c09f402d901a196432181c90646194c0a0864f005a19bc328402d8cce0af41a780190cae091c107802d00ea01e409c835508860fb40d380f7013e17c207bc657041e195431f8247072a03fc07b82cb0cc60cac2a882fb0be903de3238247049609142de85e70146152c0bf8185021e02d410480f68273091c12283810cc603ac165854b0452179a016c20f069e04e41f783ed07d6110c1aa83810cc600b4408865c828302240e140f78c8e091c11e8245039a050407b840906de081428182530a0d0dbe12382450afe160c129c3b304a50c8e0bd86428393072415e86668393194c40d864f0c8e072433085df0cce077c1ca80ff04920e74165866306560dbc1b483230bc1177e0ef839504920e74333836f06d2177a40dc6430112077c0bd81bc90330afc3e3466f848e092c33744f98336068c27c47c780261f1a40bc17502f9191e3348646902b071440a81be9027)) (q (ReplayFast.packedGroup 6 0x18bc0e581df0aa21402069c52d068a14540ec850f076e14c406984e3042208a418187cb0a4e0bc42838623100a010422883f9084605f2107c1a305320e12069c3450a2a14b408e852b03b2143c2988399067a08cc28382250522034c0d1846f009e0d5406dc2410a4d034e21c83850a4e046418380d301b611ba0ecc11d025e14aa08ec53103b20be408e41d983b20c841108567046a143a08ec1d90a5a0d1428a829507260cf41a68111023a138c3eb850e83b314c4296839303b211bc0d181a10a1e175427a41d98a5a076427a819f0bc1076629683450a2a0a5413684e303b20e740b48433081610ac22283d305fa04441da814305f6141c047850f045208fc1078545845e05f217dc2fd0a8907660b3816d03b2141a136c52d068a145414a832107320e4c17d82330a1e141c1368569044a15da2b4c52b05f214c22b3c52b068a14542968295067a09b41c245538aa6143c11cc239082214b40d081ff09e9154e0d1852c863f0c7c166454f8a620c0c271420f8a1e010402781e3035306a410785070a4e08bc1784549877214b220fc017083d11ce249847306021222209c2e908b2102c3178595090a15fc209858e8407080c12b4545844e201224fc7610d4609f43b4443d893e10f4390449f84e609f438d417582ea1a9c355826f0d5105d60ba877b04e61de20bac27d02e9111e00e812501df013c07743e783de0f9a1f1c52d03da18520d5c2250c0a06aa0dec20d037903be03987ff065618ca06dc121009e03ba06bc0db01ad0e8e00a8544867304ac12a421b81ba0dfc10d4315891a0a7c2d640d781ae001a188c447049d0b8e3f2824e859700042f142a3808e0484039410d87c6043432d867305c619c418b83110692057416582a285c7196c339829f0ce2057409d83e107820d9419c42cb874604ea086c3e30a920b2c13d866500260c5418882bd06ca043412e42cb84fa0b2c322881104de197a086c10d05c50b2e24f83e2826b0b2c09a454984f609f4137864b0cf6204433b4545806a001a1f1c3e30ce900be01780350519107e040800687c709f413d826f0c9a19f440886788747107c1f142a185fa08a41504313823a0c4a1aec24906ba0e8a29ac03d04d514ce09483288957031c10a87f310051206049809d04bd065e2408571091e065c2c8449d8ed60adc3b041598b8212720a8c4ab02a2057c0ac86ea890314cc0d18199090114ce2b5819b0909147e2c98491034616c2164c14f02b61cda161c2c30eba1dac16486d489571d4425586fa870303f4081804f070218cc04e87fe8a3704a421fc3bb0f810ba617483b70346124c24183f110090ba62ca84fd0afe0a161d4880481eb099419f83a905ea0de41a5843f0802107417480f505091466299853b033214da284c4fd044a14d227fc5530bca089c30144fd8a6e1654113857e87a308942b34195832a0f4227cc2c910250ff62b981990b2501560cd8054858f05c416340eb81d60ff2089c1130c81073e0f581ce89b70d0c3ee44ad8776113a0edc35f03b5054639a81510e0d12ae0a9873089531d4c37d874d093f0af44094499850209ec355449786d20dac3b642ed85da18aa23dc27b04e21d621ffc3ff057a0afc36b44778e06204c3ad447585720adc3d4446184ea1af222fc68f04de1a32163c0d90c710b1613f82810eb50a3e147820585360812161c2c50dae0b0c36842c5858e0b143b0444b83de14aa0f2c1e50af106560ca8191033e174a1a6c3b508960d32220c53705fe16221e8c3d10b1d10b627984eb033213921c2c45f08820e121bac1c506ea06fa0e9c1c503a6070a212c153066d0ffe3b082c10da10ff600c83ed859620220cac611032a17121ecc581044614ea1e8c5ad033215ba1e6c26f0e0103de11180f686af08340da80b081ef031c07b41e3879a078a082c3ed020a0d5a1e6c1f109b50f260f281f109fd0d5e1ab850a870b0edc1a6437580fe028a1abc2db0a110bb631382d70a3d0aa619883368393072427e85190a3508ce0b6821d81a208cc10e424185ea0322118c37b018e0f641c241e38a92078c2714211822a043c27141d982d20ffc10a41d1854a0c2a06ac0d50c71070606b82a881c3084414d80e08303060411282290a9d06062b482230bf505d613b87828063009c018410187e21312071c5d7034612b2064c3ad044a032c23088048167010c14986b280cf0c0c064403180ce12a4092803107420e7c11d810102fa038c0ba82ed000a00dc083845d016504060928031047605f41d08399073e07dc118817505da00dc08381bf03aa0dd2071c399079216e2033c3930baa0094233824103a2009425281f70202038c2eb80670bfe17442f48025094a044c1d385c703020ff41eb8303018e200a033c1f70202044c1cd81f1032e15142df8229047e100c1fc821303820694044806681c7068c25685d1004a12941d7811303ee04040d1819b0b760cf40ec8303018e089c2cc80e3034a0f4421a85df097507660fb81010b7602240e083fd014b0c0c1eb80c7044e200a033c43503b212ec052831500cd0906012846703a2129c0128641094a17240fb810107e20904260847b094612c40f8823f079a0602120c02503ee04041f88641094a17242168357048207c424c849703010d5e23a8478848300940fb8101085a0fc432084a50b92031c23b8499093e) (q (ReplayFast.packedGroup 6 0x58440c402b8292071c1758109005601143c487b70f6a1f2403b8770808b0d24363827d0f5500ae0158045057604fc0cf82910bf901160c380df001201141e1843705021dec3d387a90f920d4c3b741878292071c35586c30d8a1f2403b86a4821304240c3868105021b7a0c3c34904fe1a0a084c6e306921ba2079c2a504cd03860438005083e00940a380e108b605dc0e140e1800a00940a3805d015a01cc096810906560c6c334844d003a0524023802307360cf41c98399030e0d14131841f010e0a9c15581cb043e0c240ef836d02fa088408282dd076e067c317828f0812101c079843b069609741b283fb039a038212ec6e70f521cac3db82bb102502b6012814704ba0132023c0cf0242041c039804701590bae175830885470b7c2cf425d889a017412580710105028e00382a3014505062ff81410a9a08a42fc414184460f4209ec7f704d1004e0a080130f4e2064372401380261cec36f8331001e19aa009c0130f8e04f41f083c1066a0afc19886ce82831b34379871d0e520afc00883310282097218bc0930476070a183c31d01050c1625d84a505b2119a17dc08701610bc627985b105b206bc05885a885b702a414c42d388da067428642d188ca13ac0d184f28597076429485b08593129423382b185be056214cc51f053206840cf84c28533134c0ce86148457132c11585a085270a4c36d82bd0db90a4e15f82c10f2d08ae0ce8606822b045416f841b0b42102416682a508020bbc11585aa850b12b416b819484eb16a42b681990b1508ce0a78196842315cc0cd849083b3009401184f2838302a42d8419386b6098a0c8c25f02de06220abc3650e7d053e100829282870bac18540c783820c2a062c1430af609f413d826f018e03140ae814f0e8a204434b40c58af6050c13780c704f603140ab88110de9055e2bd814304de031c062827b02ae2044396414382861bbc0ab871e828705740a7873c818f031c0ae814f0e81031e39181570de103162bd827d0d0a055c34840af864a064414c40a983b208440a180af004e008c00f82850526064414c8193033a02a41c980c705b6114c26840a985ce024405485dd018a134407e82d5031e09d42664193852613040c982e7012202a42ee80c50c2203f416a818f04ea18320c9c393068a18040c984530c21064e16d8297046506460c9819109810a66251819d0b8d0a160ec8211028602bc00f8023004e123c1428197052708d44004285850a0e4c1a2859b0526114c2d6429385b60a5c3e3870c850b0b9c04880a90bba03142d680fd05aa063c2d48275829206bc21a4237846e1042057c0af028608440ec836105ba0ad4063c813018d017e02f805b04d109b6170856e84831e2c13e86ae842712341708464841703ac37681570e1d03ae0ae82c8815f0cb40a1821103b2082c05782df05a20afc15b850d0a460ecc130851301d60cb42868041052611b4012844f088e13cc1c984e1032214bc087861f09f61f4428240eb8f1203ac36c40af8422050c1058015015e0bbc169832900e209ec13a8051006a1e0a057c2110286082c00a80af05a60ca43c4807104de014401a8784815f0764108814304160cb410986070a3a0b6408a862504c2186c120844f088e0e54057424189960a4c119c8130e19084e18288130e1a09bc217870a818f1c3c1b28710815f098430d8631065a181c00a80410632157c18684210646035c20484cb07ae01bc038844f018e041c1c785ef058e02ba105c20b04fa18fa105c6af06ca1ac20a1c21103b20d84109815b04160ad411982df05ba13cc196802502860592119c0270046007c11982db0b5908ce190832d02521f04119819707220e4c17380050be5050e286846702860f2211fc09300a108e602582ca8467103c19685ac84270dac109421584de1c8a109c3690e5d084610982110efd084e1b583650f0107660ec821306ca0dac3c6421383b21e2c1b487b883b30d240ec870f0efe084c3c7826f04fa1e1c40886ae84270adc40941d986920764108c3690f5907661b4834903b21cbc105c15b0f8d076615b87bb04de09f43d988110d91072e0a38149089210d413141a983ea049c0558800823b1da415e875a81eb0a4407a40b186be02c2072c2eb0561036e197833681a7082c40040c7818e089c072406380c6124c0d1859480c7067c0d084c4803714c400d852b01b6143c08e846f0396138c17e822901a6018c28a829702d210ac1e9857d0351034e17e80d3031a1f3c0b384ab0a0d072e08e855308dd047608e87bd09c5047629880db0a1e08a400d852b05fa034c02e818d02ce0eac3e884bf0a0d036e06d856308dd036e298801b0a560eac047850701b610ac222823905f6138a06dc08f003614ac06d823909c5036e08d853107560bf40b480690c45006e00d846f0a5a068c06d401b863214c4069824b00ba04b40c681670a5a072c097850f033e13d43e8816f0a0e089408e804f0035072e11080d300ba06340b387d10a0e08ec08ec53109c6153c10a85250509034e08e852b01a6036e196850e81a714c406982210a5a0d1428a833d0522036c27a819f070a08ec10840db81b6138c10881ca81b7047429583450a2a0e641c982330a0e0dbc06d41cb81a60c0c0e5822f0a0d072e1a285150a5a0edc0698221062e0cf4402845108b20fe41ee840b0426) (ReplayFast.packedGroup 6 0x464027405987120e2c1c34057868a09a2029c0af032d013e19f820e805700ac0a8404782921fda022c1d1061d00fe0d68816805703ac0aa820a8027004c01580c5007e0114027804700c616ca023c02b0026011402987f70326011c0c540538056004c0628045009e00fc02982d1003e05bc3df800700b2024402b40598496063c042839f06e6030c083405781fa0822029c013005601143fb8193007e013c06280b50052005400b83cb0316063c0bb810301fa03b408980fd087e05b40bb816706da0e941b881df00a6015c114850880af0a4c1278403080a0fe422281b905d2068c17782cd0911014e2c8858f0a6e13f417e8412809f01741e5818e808f0e4c1b640458056031401f8197003a011409080ee808b00fc009802b018a065c2568195008a0eac011842d022e146417e80470b2215ac1a082850b1609842c3829500b1011e01580c5032e008c2168013008e077c1b840478452065c256819505fa0c4c16b827504c20a3a022c5750b6606642ca403f80260ef411a8202802700ac062803f0026011419682ca808b00ac0628013004600fc27985b1003a16440f882d90b520c74022820d04920bc405887ff036e011c0514045807e00ac06281c08027004c01f802b018a011400f801709e616c4247804f032e0cb4294404f85c216b402780f902061f8c3e0404f8fee166c19685910766013c29d805301fa06240b6817707b202ca029c32d0b220ca43e082ef0726062c2d9816702da08a425f8580809f139c092806b01d90116009803f0056031401485b1008a16b41968533025216440cb82ef0f820ecc1c9818f0ff2062c2d9810302ce05b40bb8581044a12fc03d853a808b00ac062803f002600a402285b10762123c08d82d50b5209842cd80570b660be414383c5067a0d0c02185710a761fe408f80cf0c65011601580c5007e123c01482970b361fdc11940138056031401f804f002a00a402285ad091e05ec009819704022002009c7f707aa166c00382970102004a022c32d0252065c3e081790089013e01f802b018a008c038806f009e014c2d884f30b5a0134196844f072a0c1c0334053805600fc06285b1005600fc06282e103b1013e0bc839c807f00ac01f8065009e18d41ce404f807e0194095801d00460cb401580c5009e16bc278807700a6013203bc4f10b5e01cc3ff805385b2169c15382a2809f00fc032812b00ee09641c783a50046091401580c5011e16d42b984f50682045c027832b01f601cc16780530b3a0a5414382ef05fa03c429e404f822e01040bc804d009e14f43e280d50b05023e01f8065025601dc12c838f074a008c122802b018a0b8427b808f008205e4026804f09b204443e280d509d1023e272832b01f601cc16784ed052a136c20b842902d20e0426c4077846a00fa032c06500560314108803f065a053c01580c500ee084c0cd826c80ef13940cd846480cb00fc015807703ea019203bc03f011e053c0148017046a02b2035c177008b0e4c0c5403f805601ac022806503f200ac03580c500ee0114054817702da059c031829900520b4400b83af0fee098c0e181a505be00fc0d184890b2e02da01fc485007e0a942c440b7890a120c1bd81aa815301943fb8189031601841cd826305f6001c00f801506ae05f2022c07700d602a410680c30182007c01580c5008a02dc0bc83d50316001c0288399043a202c18b404580c61fdc0bb823b0312062c081806104be0e4c1cc8263027a1f040638455008a068c243848d0fbe122a05bc17d02da02b640581c281530b6c03bc02b00d61fdc011801d073a05bc0bb800704c60bec0408087037901ae01580c5032e0ff4011801d085a01ac16c827505f61ffc0268073025a0b840ca406b805603140cb802307fa0834054406785b209d2032c7f703b6098a022c03f090a12f425b8265052203d40ae8720807f06842c3858d04a20de417a826508320b92015c065029200ac00f81f9008a075c2f9402b829200ac1df803f046a074a01fc02b077e052401f817703a500fe0158029002a0efc03b803f01520dc414c403f828e1124131817d047608840a481df03f60a64035818d072600fc1778327059a0b7406f8062807f02dc01f80cb01460a9405685c300cd02de03180b705a20ba4089845708b21074205862f090a09442c340b7875e06840cf847908d612bc0858231011612e415280b680d7014c07e80c901960ebc031806b01bf037c23981a30881037e0d0819f0941032e01f82df045501ae031806b0342067c23c846b095e12e4085808b046101ae16882e90226115c22c83c7081618bc2428537053e01aa064c2a5059a0bbc18587c1074a019e0338063016e0b44174811308ae1164200840b0c5e16342bf80cb0b0d02de0d0819f066612dc07a84bc80cf00fc08980a3015a130430b85570c1e010c03340ad833a12c426484cf01921352051c5b30b22045429d40778292051c01581ad008a00a400a816d0a8901160a4802b03f201140fe82da80cb05240158001005207e40548371053201160fc81a9024e0e4412d403f85a613ca015c44d0cd20194011801d004a051c0a4805d008e02b418d832b00e604b4070800705ce05bc1cd8393068a00fc131836d01e6028c16e82eb005604240228205033e0fba022c045020a11d405b819f09dd01163da87a50e4e)))) (q (q (ReplayFast.packedGroup 6 0x1341f48365026e1e8a074c2c9008e0ffc004c009020a032c24f827d0ebe1bfc1b282a8810300840be81270385018e0b881b10235016e000816303fe00840dd808102fa06dc0fb805b0106004423384a5024603a403182b0824705f423384a505b212ec130812b07da0042040c0810ff100960b7811a80470094011800081c7038c25340c983ee0322088c141053e0a4408841218f8e0f32088c49b0992066425b41078f8e041a057c29f015d043e14483468217014c04140cb8dd6204c39940979026032c1b28096821318f430c81a309ad03e616f80f8820f09bc389400d8eaa1d5c15e800c81bb1d241b28746815f04041f8847f015e12d203ec07d081900ce06e8032820b1a1c3e3869a82070b1434d827b0d3d03e628b84710a22013c29740f78b4a167c2d084890b120a8429c4049867e0d0427f804904521732079c71910261e52031c09f00c500ce01984c705220faa031c063020503c63d287c70e4d039e07480e7016103be14f863c819303240e140cb81961a4a076c1570e79034638a88130f2101b606880ed00da0adc15c87ac81a3034403687bb057a1eaa076c2b705721e5a067c1850bb6033a068c799057a1e4a067c443042d032e13b87248193032c40540a38146042a01dc037007503163c686b104fa1e0205bc04301ed016e01e805a80cb01942a384dd03d6156204ac2c7019e0862028c131018a0142042c1bf0fd6071203dc093067500a60c0802880e70ea40334071814203b2037c10f01e61dea036c109028201b41998029805217ac113861880d701ac091860b044e179a036c10902820ccc0c04033853e00ca035c1230452088c2f8401180e603e4008806a809b00b438f400f86ca003a024c341067e150a016c7a10e8e04cc37040298302156200ac34504c50046140846080030044000804900de01c4020802d0099004600080150051003637e87c70ea900260048011001a19fa035c6b704f21e7202fc315053a0a6c247405d82c2056c39440478eb61c0c3b484f90da5007605b81488007044438640018006007411a8339000100fe34f82c50ec9000e009801d06e200fc00e808300be109c11e80f100ba03bc14d869f0eb60b140428765056a0c3a000c00300021fbc0e2403f8026000400e808301e209ac01f8047102e01ec1b881e6808f00fc00e80f10476051c24f802b00d60d9c1b8804700b901ae3af86a104fa1d9a023c5b50a7a12440368592807f00040418269008e11241df8177007d016e09e812c803b004c00e808300b6017c068405b803a0cb404181f5000209a4023823500d6205c0db80c9027d0076009805b003a06dc0dd81fb00d705f4041807d007a14d40238104803b016c04a806b038600740fd812702f901ae1b083ff036a01ac40986cb0df20bcc38440958002016c0fd808304d209ac0238095037606dc082c21b102d02560fd814506c20ffc04281210ebd016e009805a810b204c343827d0e05016e0a1820d00b604140be801d007e020c03e803d04c2001c04a8084807f05f4041807d007a00fa082c1bb0476016c04181070209050e000820d02a20efc0a141518376000c000808304d20c7c13082ae807f074c0e187f7007d050e041826904d601ec40b81d30fed04fe082831f0105017609f84f300ba164209fc3e707c504ae095866c825b14d410d866c8257086c0d34125824a1272093c087101605c40034125857a0ae43ae41218dfe048439941238a961584112855482430cc40a9800f066e002c33f411f892e1d441b2875280131a6c00486d080bb07c42d8405b825a113c1c8823d00ba00740a3805a8007000c0144097812e09dc34840978f42204c391408f8386021c04782b280c3018404b411b8042001a08bc73b0e7209cc34a4105861e045c16180cd85ee04142ae4083810603343b182770d3d0466120877e822f127c36a875d09f21c12000c0010051028e05185d903d21822035c7610e961bfc03586d081df03bc08b40f980e61ebc36082770f4901ce07c807281df03bc0f681f30c25045e2c785af03e213c208ac70d0f8e1dea088c15d0f15043e079810f04fe1a9a085c5a303ca1622084c10b0211043e079877c821713f411482230b090426284853e820b0bfc181862c81f7043c1d6831081d7089c2dd4073820a0e5c075405b81f601cc0ee805b035e001a083c143059904163d283970d7103d621e80f50d15040e0e183db036503e613f827104f61ad207ac43d08bd03ce24c878904fa1ab2078c6990e9e09f43a640ef8896142a007c331001d020e066827d04de1a72016c41f005a020a076c095000d03ae13786be81c3020c15940df8d1e1f1c35b40dd85360a741f540d981b20dac1b4879a81b31ddc1b2877481ab040c07e848101d903460958072819f06c400340bf848e06c4062800681770ee43148548803302ec05f8018819b1a6c3ad82730eb1032e0c285da812f05cc06c87e08033031400c809700a101661a8830100b100ee01d80b08193048c068822d01d9031e0fb85f2818b113431040b7889a0d72059c44d0f85020e22680828163113408340af821e088c17185208153002c1f240a383de0782007c00f0849023e0d981b5030902160e4825305d901ee06e837f045e16f203bc229084210c402c406b801e0d3c1f24067844e08c2032c24d03c5018e0668632809f) (q (ReplayFast.packedGroup 5 0xc601281e70053026c002808502da033a012c00d000a20540e281bf00fe009c098801701420064012805102fa00ec08d402583aa059200cc07f03660064031817c803301fc3e9803902c90036097800c802f071400b8374801b003400281c4801b003400c8000804301fc0f381b30952014c030816d0fa605f2006c005003200841ba8071000a06fc03f814d02ca00e42a881ad004a0364252800c804b00c40148141023e068c0cd80e301d6009201cc1b300c2052a00fc4690086019200cc32d000a07140138453072a007c094801901360244003804101ae02cc01c825f021501061868328806b11f41a8847e806304041f884b5044611fa016c479098212f43e584b6804b068c2a0401b805a0094180802d004a00c400d8113011600d41bd806701f60ea430a40358bda17ac2fb804f096500c616f835100b201dc22b846b014a140a012c02505be137423184df009e1382016c0f90211009623e85590aca013c2ad40158f8e09f4349400f80c603fc0d940098ebe1f1c3834005804600241c980050182114c0138013001e09840198046801f001400f8009018602f41d08263051602c406b83a101c10016000816300120e4c007845d04c200c40128005010e107c1538079002900960108191023500560008163004a00040fb8015005900c603e8056805b08ec06a837d0159009601687c1064e03f4186818905560092016c30f002100560008021037620240be80930049003e00483cb000200841cc80150062043c041817902f6003c15a814d001a077c0fb81ff012a11dc0478089013e0202007c00900020f2c00a8031021e020c000804904720132004c0230012009c00980c1003e030c05e80b503f205241ff80cb001e204c38486cb0fb2023437c8075036606d409380bf02f9002600082070002058c0048179031605ec020802103fe07dc0a680350386069402482b5059a021c40582ef074602541bb802d008e032c090800f8ebe1d8437f800f0da100b623384a5092a073c121835907ea0fcc1fb8415088a038c1d38383009604341b28363071a025c076871f030600b204bc8130429012e14188130e560d94394404982f600040bc80c8806b00040b1818b03fe07dc0a681df011206dc026804b006a00bc11c8139056a01240068477010300a40a083af08f602ba024c08908ce129424a8113014e02e41e7843b056a012407980d106ca041c3cb40498222050402483af06960d9402dc72b0f8e1ea2026c021047e046a004c05b000207fc0fb8163029a02040bb818b01d20ad40268009008d013615a8467094a0b6425d8261054a099c04b80f5022e037409d817f07be) (ReplayFast.packedGroup 4 0x11a2008c06f055a05d2001c0e306a21292000c0030022000428d801280070014008800706e605ac0bb802b003a0eec00180330892051a001c01900ba000a00cc7670e06057c3a74011800e000400c8453072204a40558393047608d40028177029200ac0c580108033001400c802b0027017c0098021823a11da00cc007047605ec0bb8147089200cc1318013008a00fa008c053023e16d424885b10a7a01542b94007800e003e0028370801b1a9c3e38688800f00140068099001a08dc00681c50126027403d817d001e05bc003400f8002006400681c5102a01ec0be81bf0126046c0b2800f006e07540738010803306fc0e2800d012601ec0be866d007a06b408d81e70071005e36287b104ee1ea2006c00d0042053c000400d804207fc0108257072207140698017014206fc00c80c704aa154415a81ad072603f40a6800d005205f4336828d004900a615a814d005e00961318033054a011401281cd01e10096012863e8043001401081c4804b0da41b587b88043003401280210052000400281bf035a026c187806d019a01ac3b94029804a00040068005037e00840d6802501360c3c03680f7019a01ac38b815f01e500860148025000a00840df40298062009400280290073014c2544031801a00940f3809b014600c4029830f0249))) (q (ReplayFast.packedGroup 3 0x14000814d02f6088400b8003018a004c2a884a501c6119c0f882df002a056435d830500d20a94130802c8007005c003823b046a0014000817b001a0ad40018551002601bc0ba8011061a0aac072400d800e08d40028001029a05ec00680130aa20da4252400d801a01a408c834906ca134a00bc001029a001c0bd801b0f52005c02d82b7057e1edc09a86e68037001c11d822f046a0014000817b02ee088400e80030892154400d801f057a1ada00ec007047608d4000814d02f6045406f8369003e15442524019803203bc26b401980320a7c30a85650bee0eb405b401988de134c01a84b3022601ca009c0bb053e) (q (ReplayFast.packedGroup 1 0x40138003000a00040a6800702f6047c24f8103046a08bc11d802100120b0400c4009820a002413e86ff0152002c06d40038002009c003823b046a) (ReplayFast.packedGroup 0 0x23001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12418 : (runProg 6 (evenMask 217) (s12418,get4 s12418 0) p12418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h38 h44 h81 h82 h86 h88 h90 h100 h102 h104 h105 h108 h114 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u41 := (R u105 Z2083 105)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u118 (R u114 (R u113 Z2568 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2572 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2573 113) 114) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u114 (R u86 Z2792 86) 114) 118)
  have u126 := (R u118 (R u114 (R u86 Z2797 86) 114) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u99 := (R (R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108) u116 116)
  have u68 := (R (R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108) u116 116)
  have u67 := (R u99 (R u68 (R u65 Z118 65) 68) 99)
  have u4 := (R u68 Z141 68)
  have u35 := (R u99 Z1765 99)
  have good : Claims4 f s12418 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R u90 Z1432 90),Z3613,(R Z5729 u120 120)⟩,⟨(R u105 (R u65 Z441 65) 105),(R u38 Z1942 38),Z4769,(R Z6894 u104 104)⟩,⟨(R u79 Z747 79),Z2367,Z4989,(R (R Z7207 u82 82) u88 88)⟩,⟨Z1132,Z3196,(R Z5255 u120 120),(R (R Z7651 u98 98) u122 122)⟩⟩,⟨⟨(R u100 (R u68 Z183 68) 100),Z1500,Z3726,(R Z5835 u120 120)⟩,⟨(R u90 Z505 90),Z2050,Z4809,(R (R Z6956 u88 88) u116 116)⟩,⟨(R u79 Z786 79),Z2454,Z5043,(R (R Z7265 u82 82) u104 104)⟩,⟨Z1201,(R u127 Z3261 127),(R Z5295 u120 120),(R (R Z7745 u98 98) u116 116)⟩⟩,⟨⟨Z247,(R u63 (R u15 Z1569 15) 63),Z3832,Z6030⟩,⟨(R u68 Z605 68),(R u44 Z2152 44),(R Z4856 u120 120),(R Z7018 u104 104)⟩,⟨Z922,(R u63 Z2815 63),Z5091,(R Z7374 u116 116)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z3320,Z5457,(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩⟩,⟨⟨(R u79 Z340 79),(R u100 (R u99 Z1796 99) 100),Z3886,(R (R Z6206 u82 82) u104 104)⟩,⟨Z692,(R u44 Z2261 44),(R Z4918 u120 120),(R (R Z7134 u98 98) u116 116)⟩,⟨Z988,Z3071,(R Z5177 u126 126),(R (R (R Z7530 u88 88) u98 98) u122 122)⟩,⟨Z1399,Z3489,Z5648,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u90 Z1436 90),Z3618,Z5736⟩,⟨Z459,(R u99 Z2015 99),Z4777,(R Z6905 u82 82)⟩,⟨Z758,(R Z2397 u126 126),Z5005,(R (R (R Z7214 u82 82) u88 88) u122 122)⟩,⟨(R Z1176 u88 88),(R Z3203 u54 54),Z5261,(R Z7669 u104 104)⟩⟩,⟨⟨(R u68 (R Z188 u67 67) 68),Z1516,Z3758,(R Z5847 u120 120)⟩,⟨(R u79 Z539 79),(R u105 Z2116 105),Z4827,Z6974⟩,⟨(R u79 Z791 79),(R (R Z2502 u104 104) u108 108),(R Z5051 u120 120),(R (R (R Z7275 u82 82) u104 104) u116 116)⟩,⟨(R Z1259 u26 26),(R u63 Z3266 63),(R Z5300 u120 120),(R (R (R Z7753 u98 98) u104 104) u122 122)⟩⟩,⟨⟨(R u86 Z276 86),(R u127 (R u79 Z1598 79) 127),Z3854,(R Z6062 u98 98)⟩,⟨(R u15 Z622 15),Z2156,(R Z4880 u120 120),(R (R Z7035 u116 116) u122 122)⟩,⟨(R (R (R Z967 u67 67) u81 81) u115 115),Z2878,Z5125,(R (R Z7452 u98 98) u122 122)⟩,⟨Z1343,Z3399,Z5462,Z1343⟩⟩,⟨⟨Z369,(R (R (R Z1920 u97 97) u102 102) u117 117),Z4738,(R Z6254 u98 98)⟩,⟨Z710,Z2319,Z4925,(R Z7167 u116 116)⟩,⟨(R Z1046 u22 22),(R u44 Z3087 44),(R Z5192 u126 126),(R (R (R Z7551 u88 88) u104 104) u122 122)⟩,⟨Z1403,Z3517,(R Z5660 u120 120),Z1403⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1469,Z3639,(R Z5747 u120 120)⟩,⟨(R u90 Z488 90),(R u38 Z2033 38),Z4782,(R (R Z6914 u82 82) u116 116)⟩,⟨(R u15 Z762 15),(R u63 (R u15 Z2411 15) 63),(R Z5011 u126 126),(R (R Z7237 u82 82) u122 122)⟩,⟨Z1187,(R u127 Z3249 127),(R Z5265 u120 120),(R (R Z7690 u98 98) u104 104)⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1532 90),Z3763,(R (R Z5851 u120 120) u126 126)⟩,⟨(R u79 Z557 79),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z4846 u120 120),(R Z6981 u122 122)⟩,⟨Z810,(R u49 Z2598 49),(R Z5056 u126 126),(R Z7308 u88 88)⟩,⟨(R u90 Z1267 90),(R u63 Z3270 63),(R Z5310 u120 120),(R (R Z7802 u104 104) u122 122)⟩⟩,⟨⟨(R Z295 u102 102),Z1630,Z3873,(R Z6174 u82 82)⟩,⟨(R u79 Z647 79),(R u44 Z2245 44),(R Z4898 u120 120),(R (R Z7085 u88 88) u98 98)⟩,⟨Z972,Z2977,(R Z5137 u126 126),(R (R Z7509 u88 88) u116 116)⟩,⟨Z1366,Z3451,(R Z5496 u120 120),Z1366⟩⟩,⟨⟨(R u68 Z390 68),(R u38 Z1926 38),(R Z4750 u126 126),(R (R Z6363 u88 88) u98 98)⟩,⟨Z722,(R u38 Z2350 38),Z4933,(R Z7180 u82 82)⟩,⟨(R u86 Z1057 86),(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z5219 u120 120),(R Z7614 u104 104)⟩,⟨Z1413,Z3572,(R Z5692 u126 126),Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1495,Z3682,(R Z5752 u126 126)⟩,⟨(R u90 Z497 90),Z2040,Z4802,(R Z6947 u88 88)⟩,⟨(R u15 Z766 15),(R u127 (R u79 Z2437 79) 127),Z5036,(R (R Z7245 u82 82) u116 116)⟩,⟨Z1191,(R u127 Z3254 127),Z5288,(R Z7729 u122 122)⟩⟩,⟨⟨(R u65 Z233 65),(R u86 Z1540 86),Z3827,(R Z5869 u120 120)⟩,⟨(R Z586 u4 4),(R u44 Z2148 44),Z4852,(R Z6997 u98 98)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z2673 u36 36) u50 50),Z5066,(R Z7354 u98 98)⟩,⟨(R u90 Z1320 90),(R u63 Z3274 63),(R Z5440 u120 120),(R (R (R Z7831 u104 104) u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z1656 u88 88),Z3879,(R (R Z6194 u82 82) u98 98)⟩,⟨(R u79 Z658 79),(R u44 Z2252 44),Z4904,(R Z7111 u104 104)⟩,⟨Z979,(R u63 Z3025 63),Z5146,(R (R Z7523 u88 88) u98 98)⟩,⟨Z1390,Z3458,Z5601,Z1390⟩⟩,⟨⟨(R u1 Z423 1),(R u38 Z1933 38),Z4757,(R Z6627 u122 122)⟩,⟨(R u79 Z742 79),(R u38 Z2362 38),Z4955,(R (R Z7202 u82 82) u88 88)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R u63 Z3127 63),Z5240,(R Z7644 u98 98)⟩,⟨(R u90 Z1423 90),Z3589,(R (R Z5706 u120 120) u126 126),(R u90 Z1423 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z1433 90),Z3614,(R Z5731 u126 126)⟩,⟨(R u105 (R u65 Z447 65) 105),(R (R u38 Z1950 38) u54 54),Z4772,(R Z6898 u116 116)⟩,⟨(R u79 Z748 79),(R u38 Z2368 38),Z4991,(R (R (R Z7208 u82 82) u88 88) u104 104)⟩,⟨Z1136,(R Z3198 u54 54),Z5256,(R Z7660 u104 104)⟩⟩,⟨⟨(R u100 (R u68 Z185 68) 100),Z1503,Z3735,Z5839⟩,⟨Z507,(R Z2055 u36 36),(R Z4810 u120 120),(R (R Z6958 u88 88) u122 122)⟩,⟨(R u79 Z787 79),(R u44 Z2465 44),(R Z5044 u120 120),(R (R Z7269 u82 82) u116 116)⟩,⟨Z1202,(R u127 Z3263 127),Z5296,(R (R Z7747 u98 98) u122 122)⟩⟩,⟨⟨(R u38 Z262 38),(R u63 (R u15 Z1572 15) 63),Z3842,(R Z6034 u82 82)⟩,⟨(R u68 Z608 68),Z2153,Z4857,(R (R Z7019 u104 104) u116 116)⟩,⟨Z948,(R u63 Z2826 63),Z5094,(R (R Z7380 u104 104) u116 116)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z3376,Z5458,(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z4733,(R Z6218 u82 82)⟩,⟨Z694,(R u44 (R Z2263 u36 36) 44),Z4919,(R Z7154 u104 104)⟩,⟨(R u68 Z1004 68),(R u44 Z3083 44),Z5188,(R (R Z7539 u88 88) u104 104)⟩,⟨Z1400,Z3491,(R Z5650 u120 120),Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1437,Z3619,(R Z5737 u126 126)⟩,⟨Z472,(R u99 Z2022 99),Z4779,(R (R Z6907 u82 82) u98 98)⟩,⟨(R u15 Z759 15),(R (R Z2398 u102 102) u126 126),Z5008,(R Z7230 u82 82)⟩,⟨(R Z1177 u88 88),(R u63 Z3232 63),Z5262,(R (R Z7670 u104 104) u116 116)⟩⟩,⟨⟨Z194,(R u86 Z1528 86),Z3759,Z5848⟩,⟨(R u79 Z544 79),(R u105 Z2122 105),(R Z4835 u120 120),(R Z6975 u104 104)⟩,⟨(R u79 Z792 79),(R Z2504 u104 104),Z5052,(R (R (R Z7277 u82 82) u104 104) u122 122)⟩,⟨(R Z1260 u26 26),(R u63 Z3267 63),(R Z5304 u120 120),(R (R Z7763 u98 98) u116 116)⟩⟩,⟨⟨(R u86 Z281 86),(R u127 (R u79 Z1599 79) 127),Z3861,(R Z6091 u116 116)⟩,⟨(R u15 Z634 15),(R u105 Z2169 105),(R Z4886 u120 120),(R (R Z7039 u82 82) u88 88)⟩,⟨(R (R (R Z969 u67 67) u81 81) u115 115),(R Z2880 u54 54),Z5131,(R (R Z7491 u88 88) u98 98)⟩,⟨Z1345,Z3420,(R Z5463 u126 126),Z1345⟩⟩,⟨⟨(R Z375 u4 4),(R (R (R Z1922 u97 97) u102 102) u117 117),Z4740,Z6262⟩,⟨Z715,(R u105 Z2326 105),Z4926,(R (R Z7174 u82 82) u88 88)⟩,⟨(R Z1048 u22 22),(R u44 Z3091 44),Z5211,(R (R Z7563 u88 88) u122 122)⟩,⟨Z1404,Z3521,Z5661,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1470,Z3641,Z5748⟩,⟨(R u90 Z491 90),(R u38 Z2034 38),(R Z4783 u126 126),(R (R Z6916 u82 82) u122 122)⟩,⟨(R u15 Z763 15),(R u63 (R u15 Z2417 15) 63),(R Z5033 u120 120),(R Z7240 u82 82)⟩,⟨Z1188,(R u127 Z3250 127),Z5266,(R Z7693 u98 98)⟩⟩,⟨⟨(R u65 Z226 65),(R u86 Z1534 86),Z3764,Z5858⟩,⟨(R Z562 u67 67),(R (R u105 (R Z2135 u97 97) 105) u121 121),Z4847,(R Z6985 u104 104)⟩,⟨(R u49 (R u1 Z821 1) 49),Z2665,Z5058,(R (R Z7310 u88 88) u98 98)⟩,⟨(R (R Z1287 u81 81) u121 121),(R u63 Z3271 63),(R (R Z5311 u120 120) u126 126),(R (R Z7816 u116 116) u122 122)⟩⟩,⟨⟨Z300,Z1631,Z3874,(R Z6182 u82 82)⟩,⟨(R u79 Z648 79),(R u44 Z2246 44),(R Z4901 u120 120),(R (R Z7088 u88 88) u104 104)⟩,⟨Z974,(R (R Z2989 u26 26) u50 50),Z5140,(R (R Z7511 u88 88) u122 122)⟩,⟨Z1369,Z3452,(R Z5503 u120 120),Z1369⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R u38 Z1928 38),Z4751,(R (R Z6559 u98 98) u116 116)⟩,⟨Z723,Z2352,(R Z4934 u120 120),(R (R Z7181 u82 82) u104 104)⟩,⟨Z1063,(R (R Z3122 u108 108) u116 116),Z5220,Z7639⟩,⟨Z1414,Z3574,Z5703,Z1414⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z1496,Z3684,(R Z5820 u120 120)⟩,⟨(R u90 Z501 90),(R u38 Z2044 38),Z4805,(R (R Z6949 u88 88) u98 98)⟩,⟨(R u15 Z767 15),(R u127 (R u79 Z2443 79) 127),Z5038,(R (R Z7249 u82 82) u98 98)⟩,⟨Z1192,(R u127 Z3257 127),(R Z5289 u120 120),(R (R Z7731 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u86 Z1543 86) 90),Z3829,(R Z5871 u126 126)⟩,⟨(R u68 Z593 68),(R u44 Z2149 44),Z4853,(R (R Z7000 u98 98) u122 122)⟩,⟨(R (R (R Z886 u22 22) u26 26) u50 50),(R u49 Z2719 49),(R Z5070 u120 120),(R (R Z7355 u98 98) u104 104)⟩,⟨(R u90 Z1326 90),(R u127 Z3296 127),Z5443,(R (R Z7850 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1657 u88 88),Z3880,(R (R Z6195 u82 82) u98 98)⟩,⟨(R u79 Z659 79),(R u44 Z2254 44),Z4908,(R Z7118 u98 98)⟩,⟨Z981,(R u127 Z3050 127),Z5170,(R (R (R Z7524 u88 88) u98 98) u104 104)⟩,⟨Z1392,Z3463,(R Z5605 u120 120),Z1392⟩⟩,⟨⟨(R u65 Z434 65),(R u38 Z1935 38),(R Z4765 u120 120),(R Z6691 u116 116)⟩,⟨(R u79 Z743 79),(R u38 Z2363 38),(R Z4963 u120 120),(R (R Z7203 u82 82) u88 88)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R u63 Z3128 63),(R Z5244 u120 120),(R (R Z7645 u98 98) u104 104)⟩,⟨(R u90 Z1424 90),Z3591,(R Z5707 u126 126),(R u90 Z1424 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u90 Z1434 90),Z3615,Z5734⟩,⟨(R u105 (R u65 Z450 65) 105),Z2001,Z4773,(R Z6901 u82 82)⟩,⟨(R u79 Z751 79),Z2375,(R Z4999 u120 120),(R (R Z7211 u82 82) u88 88)⟩,⟨Z1141,(R Z3201 u54 54),(R Z5257 u126 126),Z7663⟩⟩,⟨⟨(R u100 (R u68 Z186 68) 100),Z1504,Z3739,(R Z5840 u120 120)⟩,⟨Z512,(R u105 Z2110 105),Z4811,(R Z6964 u104 104)⟩,⟨(R u79 Z788 79),Z2478,Z5045,(R (R Z7271 u82 82) u122 122)⟩,⟨Z1235,Z3264,(R Z5297 u126 126),(R (R Z7750 u98 98) u104 104)⟩⟩,⟨⟨(R Z268 u22 22),(R u127 (R u79 Z1589 79) 127),Z3847,(R Z6035 u82 82)⟩,⟨(R Z614 u108 108),Z2154,(R Z4858 u126 126),(R (R Z7021 u104 104) u122 122)⟩,⟨(R (R Z964 u67 67) u81 81),(R u127 Z2852 127),(R Z5099 u120 120),(R Z7392 u116 116)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),Z3395,Z5460,(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩⟩,⟨⟨Z353,(R u38 Z1873 38),Z4734,(R Z6219 u82 82)⟩,⟨Z695,(R Z2316 u41 41),Z4922,(R (R Z7155 u104 104) u116 116)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R u44 Z3085 44),(R Z5190 u120 120),(R (R Z7548 u88 88) u104 104)⟩,⟨Z1401,Z3493,Z5655,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1445,Z3620,(R Z5740 u120 120)⟩,⟨(R Z483 u26 26),(R Z2027 u104 104),Z4780,(R Z6909 u82 82)⟩,⟨(R u15 Z760 15),(R (R Z2399 u102 102) u126 126),(R Z5009 u120 120),(R (R Z7231 u82 82) u104 104)⟩,⟨(R Z1179 u88 88),(R u63 Z3247 63),Z5263,(R (R Z7672 u104 104) u122 122)⟩⟩,⟨⟨(R u1 Z213 1),Z1529,Z3761,(R Z5849 u126 126)⟩,⟨(R u79 Z550 79),(R (R u105 (R Z2130 u97 97) 105) u121 121),Z4836,Z6978⟩,⟨(R u79 Z793 79),(R (R Z2505 u104 104) u108 108),(R Z5054 u120 120),(R (R Z7287 u82 82) u116 116)⟩,⟨(R u90 Z1262 90),(R u63 Z3268 63),(R Z5307 u120 120),(R (R (R Z7767 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R u86 Z285 86),Z1606,Z3866,(R Z6099 u122 122)⟩,⟨(R u79 Z645 79),(R (R (R Z2188 u98 98) u108 108) u122 122),(R Z4891 u120 120),(R (R Z7046 u82 82) u104 104)⟩,⟨Z970,(R Z2883 u54 54),(R Z5135 u120 120),(R (R Z7502 u88 88) u98 98)⟩,⟨Z1355,Z3434,(R Z5487 u126 126),Z1355⟩⟩,⟨⟨Z377,(R (R Z1923 u97 97) u117 117),(R Z4748 u120 120),(R Z6266 u104 104)⟩,⟨Z718,Z2345,Z4929,(R Z7176 u82 82)⟩,⟨(R u86 Z1051 86),(R (R (R Z3118 u108 108) u116 116) u122 122),Z5216,(R (R (R Z7565 u88 88) u116 116) u122 122)⟩,⟨Z1411,Z3553,Z5685,Z1411⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z1471,Z3677,(R Z5750 u120 120)⟩,⟨(R u90 Z495 90),Z2038,Z4800,(R Z6922 u98 98)⟩,⟨(R u15 Z764 15),(R u63 (R u15 Z2420 15) 63),Z5034,(R (R Z7241 u82 82) u104 104)⟩,⟨Z1189,(R u127 Z3252 127),(R Z5267 u126 126),(R (R Z7694 u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),(R u90 (R u86 Z1537 86) 90),Z3794,Z5864⟩,⟨Z565,Z2136,(R Z4848 u126 126),(R Z6993 u98 98)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z2670 u36 36) u50 50),Z5061,(R (R Z7317 u88 88) u116 116)⟩,⟨(R u90 Z1315 90),(R u63 Z3272 63),(R Z5312 u126 126),(R (R Z7827 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1653 u88 88),Z3875,(R Z6186 u82 82)⟩,⟨(R u79 Z656 79),(R u44 Z2248 44),(R (R Z4902 u120 120) u126 126),(R Z7091 u88 88)⟩,⟨Z975,(R (R Z2990 u26 26) u50 50),Z5141,(R (R Z7512 u88 88) u98 98)⟩,⟨Z1381,Z3454,(R Z5506 u120 120),Z1381⟩⟩,⟨⟨Z406,(R u38 Z1929 38),Z4753,(R (R Z6567 u98 98) u122 122)⟩,⟨(R u15 Z732 15),(R u38 Z2356 38),Z4935,(R Z7184 u82 82)⟩,⟨(R (R Z1075 u81 81) u117 117),(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z5221 u126 126),(R Z7640 u116 116)⟩,⟨(R u90 Z1421 90),Z3578,(R Z5704 u126 126),(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z1497,Z3686,(R Z5832 u120 120)⟩,⟨(R u90 Z502 90),(R u38 Z2045 38),Z4806,(R Z6951 u88 88)⟩,⟨(R u15 Z768 15),(R u127 (R u79 Z2446 79) 127),(R Z5039 u120 120),(R (R (R Z7250 u82 82) u98 98) u104 104)⟩,⟨Z1199,(R u127 Z3259 127),Z5290,(R (R Z7741 u98 98) u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z1553,Z3830,(R (R Z5872 u120 120) u126 126)⟩,⟨(R u68 Z599 68),(R u44 Z2150 44),Z4854,(R Z7009 u104 104)⟩,⟨(R (R Z887 u22 22) u50 50),Z2806,Z5071,(R (R Z7359 u98 98) u116 116)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R u127 Z3297 127),Z5447,(R u90 (R Z1335 u82 82) 90)⟩⟩,⟨⟨(R u79 Z334 79),(R u49 (R u1 Z1669 1) 49),Z3881,(R Z6202 u82 82)⟩,⟨(R u79 Z660 79),(R u44 Z2255 44),Z4910,(R Z7127 u122 122)⟩,⟨Z983,(R u127 Z3051 127),Z5174,(R (R Z7527 u88 88) u98 98)⟩,⟨Z1393,Z3465,Z5606,Z1393⟩⟩,⟨⟨(R u65 Z437 65),(R u38 Z1937 38),Z4766,(R Z6699 u122 122)⟩,⟨(R u79 Z744 79),Z2364,Z4980,(R (R Z7204 u82 82) u88 88)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R u63 Z3140 63),Z5245,(R Z7648 u98 98)⟩,⟨Z1430,Z3595,Z5725,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u90 Z1435 90),Z3617,(R Z5735 u120 120)⟩,⟨(R u105 (R u65 Z452 65) 105),(R Z2002 u35 35),Z4776,(R (R Z6903 u82 82) u88 88)⟩,⟨(R u79 Z757 79),Z2378,Z5000,(R (R (R Z7212 u82 82) u88 88) u116 116)⟩,⟨Z1168,(R Z3202 u54 54),Z5260,(R Z7664 u116 116)⟩⟩,⟨⟨(R u100 (R u68 Z187 68) 100),Z1510,Z3756,Z5841⟩,⟨(R u15 Z518 15),(R u105 Z2113 105),(R Z4812 u126 126),(R Z6972 u98 98)⟩,⟨(R u79 Z790 79),(R (R Z2501 u104 104) u108 108),Z5049,(R (R Z7274 u82 82) u104 104)⟩,⟨(R Z1257 u26 26),(R u63 Z3265 63),Z5299,(R (R (R Z7751 u98 98) u104 104) u116 116)⟩⟩,⟨⟨Z275,(R u127 (R u79 Z1595 79) 127),Z3848,Z6038⟩,⟨(R u15 Z621 15),Z2155,Z4879,(R Z7031 u116 116)⟩,⟨(R (R (R Z966 u67 67) u81 81) u115 115),(R (R (R Z2855 u115 115) u117 117) u120 120),Z5116,(R (R Z7450 u98 98) u116 116)⟩,⟨Z1341,Z3397,(R Z5461 u120 120),Z1341⟩⟩,⟨⟨Z356,(R (R (R Z1918 u97 97) u102 102) u117 117),Z4736,(R (R Z6230 u82 82) u122 122)⟩,⟨Z704,(R Z2318 u41 41),Z4924,(R (R Z7157 u104 104) u122 122)⟩,⟨Z1023,Z3086,(R (R Z5191 u120 120) u126 126),(R (R (R Z7549 u88 88) u104 104) u116 116)⟩,⟨Z1402,Z3496,Z5656,Z1402⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1452,Z3633,(R Z5744 u120 120)⟩,⟨Z486,(R u38 Z2032 38),(R Z4781 u120 120),(R (R Z6910 u82 82) u104 104)⟩,⟨(R u15 Z761 15),(R (R Z2400 u102 102) u126 126),Z5010,(R (R Z7235 u82 82) u116 116)⟩,⟨(R Z1180 u88 88),(R u127 Z3248 127),Z5264,(R Z7682 u116 116)⟩⟩,⟨⟨(R u65 Z221 65),(R u90 (R u86 Z1531 86) 90),Z3762,(R Z5850 u120 120)⟩,⟨(R u79 Z551 79),(R (R u105 (R Z2133 u97 97) 105) u121 121),Z4838,(R Z6979 u116 116)⟩,⟨(R u79 Z794 79),(R u49 Z2515 49),(R (R Z5055 u120 120) u126 126),(R (R (R Z7291 u82 82) u116 116) u122 122)⟩,⟨(R u90 Z1264 90),(R u63 Z3269 63),Z5308,(R Z7799 u104 104)⟩⟩,⟨⟨(R u86 Z287 86),Z1629,Z3868,(R Z6102 u82 82)⟩,⟨(R u79 Z646 79),(R u44 Z2243 44),(R Z4895 u120 120),(R Z7061 u104 104)⟩,⟨Z971,(R u49 Z2921 49),Z5136,(R (R Z7505 u88 88) u104 104)⟩,⟨Z1364,Z3436,(R Z5491 u120 120),Z1364⟩⟩,⟨⟨(R u68 Z380 68),(R u38 Z1925 38),Z4749,Z6278⟩,⟨Z721,Z2348,Z4930,(R (R Z7178 u82 82) u98 98)⟩,⟨(R u86 Z1052 86),(R (R Z3120 u108 108) u122 122),Z5218,(R (R Z7590 u98 98) u104 104)⟩,⟨Z1412,Z3557,(R Z5690 u120 120),Z1412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z1494,Z3680,(R (R Z5751 u120 120) u126 126)⟩,⟨Z496,Z2039,Z4801,(R Z6929 u116 116)⟩,⟨(R u15 Z765 15),(R u63 (R u15 Z2421 15) 63),(R Z5035 u126 126),(R Z7244 u82 82)⟩,⟨Z1190,(R u127 Z3253 127),Z5285,(R (R Z7696 u98 98) u122 122)⟩⟩,⟨⟨(R u65 Z232 65),(R u90 Z1538 90),Z3823,(R Z5868 u126 126)⟩,⟨(R u44 Z581 44),(R u44 Z2147 44),Z4851,(R (R Z6994 u98 98) u104 104)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z2671 u36 36) u50 50),Z5062,(R Z7340 u116 116)⟩,⟨(R u90 Z1317 90),(R u63 Z3273 63),Z5432,(R (R Z7829 u104 104) u122 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1654 u88 88),Z3878,(R Z6190 u82 82)⟩,⟨(R u79 Z657 79),(R u44 Z2249 44),(R Z4903 u126 126),(R (R Z7094 u88 88) u122 122)⟩,⟨Z977,(R u63 Z3024 63),(R Z5145 u120 120),(R (R Z7521 u88 88) u122 122)⟩,⟨Z1382,Z3456,(R (R Z5507 u120 120) u126 126),Z1382⟩⟩,⟨⟨(R u1 Z414 1),(R u38 Z1931 38),Z4756,(R Z6619 u116 116)⟩,⟨(R u15 Z741 15),(R u38 Z2359 38),(R Z4936 u126 126),(R (R Z7185 u82 82) u116 116)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z3124,Z5236,(R Z7642 u122 122)⟩,⟨(R u90 Z1422 90),Z3579,(R Z5705 u120 120),(R u90 Z1422 90)⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z1499,Z3691,Z5833⟩,⟨(R u90 Z504 90),(R u38 Z2046 38),Z4807,(R (R Z6952 u88 88) u104 104)⟩,⟨(R u79 Z785 79),(R u127 (R u79 Z2447 79) 127),Z5040,(R (R (R Z7254 u82 82) u98 98) u116 116)⟩,⟨Z1200,(R u127 Z3260 127),Z5294,(R Z7744 u98 98)⟩⟩,⟨⟨Z244,(R u63 (R u15 Z1563 15) 63),Z3831,(R Z5887 u82 82)⟩,⟨(R u68 Z602 68),(R u44 Z2151 44),Z4855,Z7012⟩,⟨(R (R (R Z889 u22 22) u26 26) u50 50),(R u63 Z2814 63),(R Z5072 u126 126),(R (R Z7361 u98 98) u122 122)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R u127 Z3300 127),(R Z5451 u120 120),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1736 u36 36) u50 50),Z3885,(R Z6203 u82 82)⟩,⟨Z689,(R u44 Z2258 44),Z4913,(R (R Z7130 u98 98) u104 104)⟩,⟨Z985,(R u127 Z3063 127),(R Z5175 u120 120),(R (R (R Z7528 u88 88) u98 98) u116 116)⟩,⟨Z1394,Z3488,Z5636,Z1394⟩⟩,⟨⟨(R u65 Z440 65),(R u38 Z1939 38),(R Z4767 u126 126),(R Z6887 u88 88)⟩,⟨(R u79 Z745 79),(R u38 Z2366 38),(R Z4988 u120 120),(R (R (R Z7205 u82 82) u88 88) u98 98)⟩,⟨Z1130,(R u127 Z3166 127),Z5247,(R (R Z7649 u98 98) u116 116)⟩,⟨(R u90 Z1431 90),Z3596,Z5728,(R u90 Z1431 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12418 ok12418)
