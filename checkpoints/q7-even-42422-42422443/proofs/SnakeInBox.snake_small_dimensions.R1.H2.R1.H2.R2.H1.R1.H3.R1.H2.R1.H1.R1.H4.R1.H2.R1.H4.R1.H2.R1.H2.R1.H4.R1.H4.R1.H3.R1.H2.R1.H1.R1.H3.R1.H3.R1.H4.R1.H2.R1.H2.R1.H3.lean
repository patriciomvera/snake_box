import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s38070 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249050873) (lf 8707601867903835865096) (lf 90117)) (node (lf 1564815) (lf 927833893154439208) (lf 9002812842170206535722) (lf 1564815)) (node (lf 1581247) (lf 9298239960631389061144) (lf 1581247) (lf 1581247)) (node (lf 16443547813) (lf 115461539487826) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325701) (lf 3244331) (lf 7748299120674179547148) (lf 92919001325701)) (node (lf 128104447402149) (lf 1135012670153392192) (lf 8707908141265799938108) (lf 128104447402149)) (node (lf 6241787981) (lf 6862972514117985091624) (lf 6241787981) (lf 6241787981)) (node (lf 110016382146554406048989228) (lf 860278798225293332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570207763) (lf 3391835) (lf 6125057704176870785044) (lf 5570207763)) (node (lf 7583686673) (lf 837761893560287248) (lf 7583686673) (lf 7583686673)) (node (lf 6241820693) (lf 981897974504865836) (lf 6241820693) (lf 6241820693)) (node (lf 16309182643) (lf 860285396771553322) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253513) (lf 107214061027344) (lf 7453250307880231714852) (lf 1253513)) (node (lf 12282306713) (lf 1080981565829988368) (lf 12282306713) (lf 12282306713)) (node (lf 68725718491165) (lf 7822347334334842257472) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250203) (lf 990906280049344592) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335435) (lf 3293443) (lf 9002776794681489833992) (lf 1335435)) (node (lf 319523) (lf 116561319460908) (lf 8707854088174666743850) (lf 319523)) (node (lf 1630279) (lf 963856087935975452) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 846751500964691976) (lf 15503777959) (lf 15503777959))) (node (node (lf 80396297311661228071944203) (lf 3391803) (lf 7674593209172499939340) (lf 80396297311661228071944203)) (node (lf 90068884532266470469812234) (lf 963883583041880142) (lf 8707854103567829532742) (lf 90068884532266470469812234)) (node (lf 114912858300559) (lf 8855301938875533361192) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 990873288258060308) (lf 7584210991) (lf 7584210991))) (node (node (lf 46730922074117) (lf 3178861) (lf 8560054943508725055508) (lf 46730922074117)) (node (lf 63225878470707) (lf 116553870049296) (lf 63225878470707) (lf 63225878470707)) (node (lf 12617996332616565440534) (lf 7822239238048180518958) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114389) (lf 891810589130145842) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618171440365453450) (lf 138551552344080) (lf 8707709969688055742500) (lf 8043618171440365453450)) (node (lf 67624059232307) (lf 6420223625954293252120) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 9298276011418640646208) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 1044956066809110620) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 7453376393276635529224) (lf 9463472261)) (node (lf 1368103) (lf 1080971124630487086) (lf 9002920932959310135346) (lf 1368103)) (node (lf 581641) (lf 7896071240443822080028) (lf 581641) (lf 581641)) (node (lf 136905372803241) (lf 1098953083654496264) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 24740957921293) (lf 3260741) (lf 7453331359479384997900) (lf 24740957921293)) (node (lf 59926403964941) (lf 1117012562409111587) (lf 9003074068540780544074) (lf 59926403964941)) (node (lf 5436465169) (lf 963865983540641836) (lf 5436465169) (lf 5436465169)) (node (lf 7584194641) (lf 936853736860024868) (lf 7584194641) (lf 7584194641))) (node (node (lf 1677910035) (lf 3252619) (lf 8117459186528457113620) (lf 1677910035)) (node (lf 12685041813) (lf 1135002771930857488) (lf 12685041813) (lf 12685041813)) (node (lf 1745049) (lf 9150666020136072118318) (lf 1745049) (lf 1745049)) (node (lf 16577781943) (lf 945860937725395004) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186381) (lf 1080953530968047640) (lf 8707809048879858073636) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 7822203197156533583896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13060808272824844976162) (lf 1117012562409111628) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 139104664395965) (lf 6567671468958578475016) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 8117513223126915891208) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 954870335869190202) (lf 8560181066288524214332) (lf 8486285992611741450374)) (node (lf 12175328519692063694858) (lf 8043744272225569259548) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15906726059) (lf 909804096918732812) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239499) (lf 3408207) (lf 8560199054298754662412) (lf 3154239499)) (node (lf 131403384971431) (lf 1116976278524854288) (lf 9003074085033454960744) (lf 131403384971431)) (node (lf 133605092925651) (lf 1116994970222805036) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011597586640) (lf 891817740720455718) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 18143619751945) (lf 3383707) (lf 9002956945263654748180) (lf 18143619751945)) (node (lf 30239992635415) (lf 116553870311440) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407790235) (lf 1116994970222952506) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114409) (lf 1062958376529264710) (lf 16712114409) (lf 16712114409))) (node (node (lf 270363) (lf 89620667269148) (lf 7674737338654227218470) (lf 270363)) (node (lf 12953559227) (lf 963853888912982040) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 9150566961834990714964) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 7453151213295266594824) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 155659) (lf 17249018097) (lf 6936723444023752441864) (lf 155659)) (node (lf 2214830097) (lf 1080971124227833896) (lf 8117414162626811232298) (lf 2214830097)) (node (lf 1581121) (lf 7084306414808068325404) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 134153237332063) (lf 7047274535) (lf 7047274535))) (node (node (lf 756688309476966532) (lf 3244337) (lf 9002677717688710758412) (lf 756688309476966532)) (node (lf 11342749833) (lf 116559171977292) (lf 8117477228414757322822) (lf 11342749833)) (node (lf 6241755149) (lf 7822203205952626606120) (lf 6241755149) (lf 6241755149)) (node (lf 139104396091627) (lf 860285395295158292) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3178845) (lf 7305649324896429572116) (lf 10134659219)) (node (lf 4362444817) (lf 954855485616750608) (lf 4362444817) (lf 4362444817)) (node (lf 16443416787) (lf 981901273039798316) (lf 16443416787) (lf 16443416787)) (node (lf 112434676557187077582389332) (lf 936853737262678058) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3959660571) (lf 10939367440) (lf 8707628904894762926116) (lf 3959660571)) (node (lf 1581209) (lf 1117012562409111568) (lf 1581209) (lf 1581209)) (node (lf 105181121517887267174711324) (lf 9298086860234290741312) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2072701) (lf 1062963868517261392) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 8117369107938839773192) (lf 7158066364012550996100)) (node (lf 1368227) (lf 138549404860460) (lf 7305757427780161077298) (lf 1368227)) (node (lf 6912925767) (lf 7084333436405832597532) (lf 6912925767) (lf 6912925767)) (node (lf 7047258153) (lf 891787499385962504) (lf 7047258153) (lf 7047258153))) (node (node (lf 13624254603) (lf 3178813) (lf 7305676342096147333132) (lf 13624254603)) (node (lf 1053944579064422562) (lf 1135020368882270286) (lf 9003074066341757288518) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 1134999473396219944) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 1062930883168428052) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046450943836164) (lf 3342701) (lf 7453286327881157722132) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 136347495268368) (lf 12550856883) (lf 12550856883)) (node (lf 16577650899) (lf 9150422825756193669166) (lf 16577650899) (lf 16577650899)) (node (lf 16443547861) (lf 945860937054306354) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537319477269) (lf 89620398571544) (lf 7748524313849688014884) (lf 33537319477269)) (node (lf 67623924949019) (lf 783709901133545496) (lf 67623924949019) (lf 67623924949019)) (node (lf 2105565) (lf 1117005965339246668) (lf 2105565) (lf 2105565)) (node (lf 139105067245789) (lf 1098999263142838335) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11074117765) (lf 3473689) (lf 8560181037701221892104) (lf 11074117765)) (node (lf 56628540137479) (lf 1135014320159031342) (lf 8560235103986494619698) (lf 56628540137479)) (node (lf 860169) (lf 927827290380402716) (lf 860169) (lf 860169)) (node (lf 1117020816129425576) (lf 738667311078342668) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 80999653353768227677749252) (lf 3211591) (lf 8560136003903971360780) (lf 80999653353768227677749252)) (node (lf 4094009357) (lf 1135039060579942512) (lf 8707854109065387671632) (lf 4094009357)) (node (lf 7583965201) (lf 837769590141796396) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 990896932388569124) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 3449251) (lf 7674755343157132083220) (lf 5838921751)) (node (lf 1548453) (lf 963872580610506768) (lf 1548453) (lf 1548453)) (node (lf 51133398278219) (lf 7822284278442500816950) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 1062954528037240892) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 103914654638221) (lf 756694358065217564) (lf 8707908128071660404772) (lf 103914654638221)) (node (lf 35738222026797) (lf 8855274908481676066840) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 1135043453861691468) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345000124) (lf 7674476113383164837896) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 8560280116893024223240) (lf 13356032135)) (node (lf 2751782949) (lf 927847087293972544) (lf 8117477222917199183932) (lf 2751782949)) (node (lf 981897982089117834) (lf 783718697226567720) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 945832893937762316) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 3162451) (lf 8117504218126684389388) (lf 13892706443)) (node (lf 1071961176664260750) (lf 783712100156669968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 954868679756480556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 936853736994242598) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893333) (lf 3506559) (lf 8707908119275567382548) (lf 10268893333)) (node (lf 12282388647) (lf 136347495530512) (lf 12282388647) (lf 12282388647)) (node (lf 1126020867820175514) (lf 8043744288718243676218) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2040041) (lf 936859779543466058) (lf 2040041) (lf 2040041))) (node (node (lf 778267) (lf 963877533110681628) (lf 8707773021182350671910) (lf 778267)) (node (lf 16980091067) (lf 1134990677303197720) (lf 16980091067) (lf 16980091067)) (node (lf 7047258149) (lf 9298140915524447191126) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 8559955857719852957704) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204357) (lf 2105537) (lf 9002758780282980319240) (lf 1204357)) (node (lf 4362346513) (lf 100066497314860) (lf 8117459198623085019178) (lf 4362346513)) (node (lf 17248559293) (lf 9297915703657241051164) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 666607518017028104) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3277107) (lf 7453223273088327909388) (lf 1006739467)) (node (lf 1044928033423917192) (lf 119857706909772) (lf 8560226107782356140102) (lf 1044928033423917192)) (node (lf 61028331806795) (lf 8855256902879259574312) (lf 61028331806795) (lf 61028331806795)) (node (lf 131957302051044) (lf 891794096455729172) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12013723795) (lf 3318163) (lf 8560027921910960783380) (lf 12013723795)) (node (lf 7583834153) (lf 1116985074618007568) (lf 7583834153) (lf 7583834153)) (node (lf 134704470319253) (lf 1080981565829988396) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028083) (lf 990885382885965866) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 116561319460880) (lf 8707664933691781955620) (lf 10537361547)) (node (lf 2039961) (lf 702645107706527768) (lf 2039961) (lf 2039961)) (node (lf 139103053766869) (lf 9298113881832055013440) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732019261) (lf 990907373118521426) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 7305757404690416893960) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 878304193596047406) (lf 7453376416366379712562) (lf 10773096719422698307588)) (node (lf 127007486173319) (lf 837755297698627612) (lf 127007486173319) (lf 127007486173319)) (node (lf 8121032745) (lf 945860934235734024) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624369291) (lf 3375425) (lf 8560054939110678544396) (lf 13624369291)) (node (lf 3020251173) (lf 1117009268907638868) (lf 9002947967751213940810) (lf 3020251173)) (node (lf 936862535504150670) (lf 9150666016837537234984) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040943791) (lf 747687704472633380) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408787) (lf 3457393) (lf 9002812830075578630164) (lf 14295408787)) (node (lf 133603213631667) (lf 864786790262095888) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650839) (lf 7896071250339426730030) (lf 16577650839) (lf 16577650839)) (node (lf 8121147447) (lf 1062954527366152242) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569869) (lf 864780748853870616) (lf 8117477209723059650596) (lf 51131384569869)) (node (lf 103916399583387) (lf 83567984345112) (lf 103916399583387) (lf 103916399583387)) (node (lf 2105505) (lf 1080980466318344268) (lf 2105505) (lf 2105505)) (node (lf 139105067049149) (lf 1062977062656868447) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 8117477194329896861704) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 107214598144054) (lf 8707854092572713254962) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 1116978477548535836) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449976939) (lf 765688908842614796) (lf 7449976939) (lf 7449976939))) (node (node (lf 85771370446980) (lf 3424585) (lf 7674737324360576057356) (lf 85771370446980)) (node (lf 59927477723173) (lf 83565836697616) (lf 9003074071839315427408) (lf 59927477723173)) (node (lf 50033618231379) (lf 963870381587218476) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057856721) (lf 1062939679261188132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429659287) (lf 3219847) (lf 8707773011286746021908) (lf 14429659287)) (node (lf 2007205) (lf 927847081589604368) (lf 2007205) (lf 2007205)) (node (lf 121510733439179) (lf 8855401025763917086774) (lf 121510733439179) (lf 121510733439179)) (node (lf 1693423836756607080) (lf 909835982755938374) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 121508719730837) (lf 783715955829489692) (lf 8707628905994274553894) (lf 121508719730837)) (node (lf 68723570860077) (lf 7822284261949826400280) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 9150548944137946316878) (lf 1892547) (lf 1892547)) (node (lf 1056887) (lf 8707493781512778776584) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1677795335) (lf 3326245) (lf 9003056017858387312648) (lf 1677795335)) (node (lf 7046766631) (lf 963875884313002048) (lf 8707800054874742849596) (lf 7046766631)) (node (lf 5436448843) (lf 92364077367336) (lf 5436448843) (lf 5436448843)) (node (lf 62129722712141) (lf 1044912086343999500) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 927837190347636870) (lf 3293523) (lf 8707809035685718540300) (lf 927837190347636870)) (node (lf 4362461229) (lf 954848888546885648) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 1116998268757737516) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 990896932522786854) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253527) (lf 89620666875920) (lf 7453232293481722200100) (lf 1253527)) (node (lf 16577388695) (lf 1080977167783411728) (lf 16577388695) (lf 16577388695)) (node (lf 68725718605909) (lf 9298276008120105762874) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 1044946177043005514) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319067) (lf 1135014318951071772) (lf 9002947947960004640806) (lf 1319067)) (node (lf 139101174472861) (lf 8043735262827291246616) (lf 139101174472861) (lf 139101174472861)) (node (lf 958565) (lf 9298239996915272777818) (lf 958565) (lf 958565)) (node (lf 1958079) (lf 6272631650169745866760) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 7674611221371986198536) (lf 1204359)) (node (lf 12953329817) (lf 10939367468) (lf 9002920928561263624234) (lf 12953329817)) (node (lf 1728707) (lf 864776894657429532) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 860278797419986952) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033287691) (lf 3424567) (lf 8707601870102859120652) (lf 5033287691)) (node (lf 58827831894059) (lf 136350381572172) (lf 8560235114981610897478) (lf 58827831894059)) (node (lf 100949364644900102929465358) (lf 9297996775047603634216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 936830092729516052) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 3260771) (lf 8560036929110215540756) (lf 14161436819)) (node (lf 11216124825265393434640) (lf 102258474057744) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134705007206549) (lf 1117024657037197356) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662549) (lf 1098983323848310826) (lf 16443662549) (lf 16443662549))) (node (node (lf 14698111123) (lf 131952334995472) (lf 7674692301558441803812) (lf 14698111123)) (node (lf 16711491737) (lf 7822122132363240767512) (lf 16711491737) (lf 16711491737)) (node (lf 14832803997) (lf 9298122889031309770816) (lf 14832803997) (lf 14832803997)) (node (lf 68727329366077) (lf 1062964968028889170) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 106501) (lf 3178773) (lf 8117414143935113560072) (lf 106501)) (node (lf 10773348923200854310916) (lf 107214061273134) (lf 8707755013380910923826) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 9150422815860589019164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915945) (lf 1044909887320743944) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42332338626571) (lf 3522881) (lf 7674647252368028483596) (lf 42332338626571)) (node (lf 33538124898341) (lf 1117010368419266646) (lf 8707854105766852788298) (lf 33538124898341)) (node (lf 1712209) (lf 864786790262095916) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 860290893927120932) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295474325) (lf 3178869) (lf 9002857866071852417044) (lf 14295474325)) (node (lf 1466533) (lf 963865983540641808) (lf 1466533) (lf 1466533)) (node (lf 2040023) (lf 9298023799943902789678) (lf 2040023) (lf 2040023)) (node (lf 16712130791) (lf 909832140706365500) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663780156267462668) (lf 927848735823216664) (lf 8560226089090658467876) (lf 85837127663780156267462668)) (node (lf 138001260109979) (lf 1080947480969183256) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 1080981565829988428) (lf 942181) (lf 942181)) (node (lf 141304224653533) (lf 1099008059235991647) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3522845) (lf 8117504215927661133832) (lf 9597689991)) (node (lf 127005875364007) (lf 878307492936286266) (lf 9003074055346641010738) (lf 127005875364007)) (node (lf 12175328519692063703115) (lf 8043708243428550230044) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7181262891) (lf 846753702135431180) (lf 7181262891) (lf 7181262891))) (node (node (lf 10470137988) (lf 3260747) (lf 8707754992490189996044) (lf 10470137988)) (node (lf 3154468903) (lf 954846689523597328) (lf 9003056058540317540434) (lf 3154468903)) (node (lf 12470404365078758055954) (lf 864793387331960876) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1153054011731837160) (lf 1098968476817285156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429905047) (lf 3441021) (lf 8707800032884510294036) (lf 14429905047)) (node (lf 16443220117) (lf 1080969471201902608) (lf 16443220117) (lf 16443220117)) (node (lf 138003542139035) (lf 8855301948771138011194) (lf 138003542139035) (lf 138003542139035)) (node (lf 2040055) (lf 990900782491205702) (lf 2040055) (lf 2040055))) (node (node (lf 8117414157133615939732) (lf 837759151358033948) (lf 7305757421183091310630) (lf 8117414157133615939732)) (node (lf 68723839311901) (lf 9150449835259330035736) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 9150666037728258162766) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 6272559592575707807752) (lf 974959) (lf 974959)))) (node (node (node (lf 2751602697) (lf 3260711) (lf 6567707499954620760076) (lf 2751602697)) (node (lf 57727112224777) (lf 1080969471201902627) (lf 9002956967253887303740) (lf 57727112224777)) (node (lf 5167996941) (lf 981877083783659560) (lf 5167996941) (lf 5167996941)) (node (lf 62129722466349) (lf 1098983321835044876) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435957257) (lf 3473751) (lf 9003001976861882023948) (lf 5435957257)) (node (lf 3154452497) (lf 1134992876326060048) (lf 3154452497) (lf 3154452497)) (node (lf 7852433491) (lf 136347495530540) (lf 7852433491) (lf 7852433491)) (node (lf 16577880275) (lf 1062954526560845862) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253525) (lf 2953076752) (lf 8707610890496253411364) (lf 1253525)) (node (lf 1499289) (lf 1080980466318344208) (lf 1499289) (lf 1499289)) (node (lf 68725718605853) (lf 981890277923455040) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 1098989372571549770) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269911) (lf 878301994170105896) (lf 8707908129171172032550) (lf 1269911)) (node (lf 532543) (lf 8855419023669752184856) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 105014501302310) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 7453223270889304653832) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 9002749773083725561864) (lf 155653)) (node (lf 855771900466610318) (lf 927848736896958504) (lf 7305757423382114566186) (lf 855771900466610318)) (node (lf 1564859) (lf 756690502258327580) (lf 1564859) (lf 1564859)) (node (lf 1099008067021611172) (lf 120959097626716) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 756688309476966532) (lf 3309867) (lf 8117234002149041668108) (lf 756688309476966532)) (node (lf 11342766217) (lf 1135014321366990912) (lf 9003056046445689634876) (lf 11342766217)) (node (lf 7315529805) (lf 7084333443002902364200) (lf 7315529805) (lf 7315529805)) (node (lf 110016824881924623630434348) (lf 747678908379611156) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3422773267) (lf 3440987) (lf 6272631656766815633428) (lf 3422773267)) (node (lf 4362444841) (lf 864783491727163408) (lf 4362444841) (lf 4362444841)) (node (lf 64327672045589) (lf 1080977167783411756) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 860290894329774122) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 102265520603152) (lf 7674611236765148987428) (lf 1269787)) (node (lf 16711606441) (lf 1117010363385823248) (lf 16711606441) (lf 16711606441)) (node (lf 12839492372788973043788) (lf 7896134310629814681664) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16846250171) (lf 990906273606893648) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3318163) (lf 6936777487219280986120) (lf 1597579)) (node (lf 352291) (lf 119857706909740) (lf 9003001993354556440618) (lf 352291)) (node (lf 5839118407) (lf 981870486713892892) (lf 5839118407) (lf 5839118407)) (node (lf 9076870068535266164902) (lf 860290892048072712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3440955) (lf 8707610877302113878028) (lf 9597722763)) (node (lf 102816082649227) (lf 981897981551394894) (lf 9003002008747719229510) (lf 102816082649227)) (node (lf 131405666967751) (lf 9298023796645367906344) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960495) (lf 1044940126843371540) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182728842672787832836) (lf 3244397) (lf 8707628896098669903892) (lf 10182728842672787832836)) (node (lf 11289668611578869858322) (lf 117653515894800) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12618104422856248672278) (lf 8855256906177794457646) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461525) (lf 909832140035276850) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286173) (lf 734172511369134104) (lf 9002857874867945439268) (lf 1286173)) (node (lf 67624059232283) (lf 7084306412609045069848) (lf 67624059232283) (lf 67624059232283)) (node (lf 778327) (lf 954876376337989708) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 1062970465587003455) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 7674737322161552801800) (lf 10000343173)) (node (lf 30239724216359) (lf 1116988376039227438) (lf 8560226096787239862322) (lf 30239724216359)) (node (lf 7047012361) (lf 8855301932278463594524) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621465828) (lf 860268902083624972) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42333143965709) (lf 3293509) (lf 7674692288364302270476) (lf 42333143965709)) (node (lf 4094009381) (lf 1117012567442522202) (lf 8117513262709334491216) (lf 4094009381)) (node (lf 62127843434513) (lf 1080959575597105196) (lf 62127843434513) (lf 62127843434513)) (node (lf 8657969257) (lf 936838888822538276) (lf 8657969257) (lf 8657969257))) (node (node (lf 1677910023) (lf 3375481) (lf 8560181044298291658772) (lf 1677910023)) (node (lf 16443220147) (lf 864791188308672528) (lf 16443220147) (lf 16443220147)) (node (lf 2039961) (lf 7084387493895012302902) (lf 2039961) (lf 2039961)) (node (lf 16577650871) (lf 990896933999181884) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230797) (lf 1080971123154092056) (lf 8560280132286187012132) (lf 121506572230797)) (node (lf 9224227824150619963546) (lf 7084387477402337886232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 1135026961187029068) (lf 1892581) (lf 1892581)) (node (lf 139104127525053) (lf 6936606350433440595976) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 8560235080896750436360) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 981891933633462330) (lf 8707755018878469062716) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 8855401011470265925660) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 936853735249412108) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3440975) (lf 8707773006888699510796) (lf 3154239495)) (node (lf 131403384971407) (lf 1134990677302771728) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 1135009369000722476) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 891803992060379174) (lf 1990771) (lf 1990771))) (node (node (lf 10330320810210796666888) (lf 3408255) (lf 8560280123490093989908) (lf 10330320810210796666888)) (node (lf 65424633258023) (lf 117653516156944) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020867820241098) (lf 8043735281518988918842) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2040053) (lf 1062958370959122502) (lf 2040053) (lf 2040053))) (node (node (lf 270351) (lf 107212853313564) (lf 8117459196424061763622) (lf 270351)) (node (lf 106115557187741) (lf 981868287690899480) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 9298140914424935563348) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 7674512142180183867400) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 9518673074317735018500) (lf 2105593) (lf 8117315064743311228936) (lf 9518673074317735018500)) (node (lf 4362346525) (lf 1116999921246863400) (lf 8560136020396645777450) (lf 4362346525)) (node (lf 8657575997) (lf 756690504405811228) (lf 8657575997) (lf 8657575997)) (node (lf 7449927719) (lf 860264503768612872) (lf 7449927719) (lf 7449927719))) (node (node (lf 92369178402950) (lf 3162419) (lf 6272631652368769122316) (lf 92369178402950)) (node (lf 15637749925) (lf 116561319460940) (lf 8560199086184591867974) (lf 15637749925)) (node (lf 7315496973) (lf 8855220874082240544808) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091621) (lf 860290892853379092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3244381) (lf 7674584206371291693076) (lf 10403094675)) (node (lf 7583834157) (lf 963862685005709328) (lf 7583834157) (lf 7583834157)) (node (lf 14295916693) (lf 1080980466318344236) (lf 14295916693) (lf 14295916693)) (node (lf 13724936103172250681444) (lf 936842187357421610) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6107144219) (lf 13086851088) (lf 9002776810074652622884) (lf 6107144219)) (node (lf 2040001) (lf 1117024657037197328) (lf 2040001) (lf 2040001)) (node (lf 14832853205) (lf 8043735284817523802176) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084845) (lf 1098992666072973375) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1089541) (lf 3244301) (lf 8560090965708674318344) (lf 1089541)) (node (lf 1400995) (lf 819750800632234030) (lf 8117414167024857743410) (lf 1400995)) (node (lf 5839052807) (lf 7084369465202851627036) (lf 5839052807) (lf 5839052807)) (node (lf 8121098345) (lf 909801897895477256) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476787339) (lf 3244349) (lf 7453250294686092181516) (lf 11476787339)) (node (lf 1053937981793255562) (lf 963886881576763476) (lf 8117504252211544850506) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 8043708250025619996712) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 1098983322371915796) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981046451145187332) (lf 3285391) (lf 7748434233061047418900) (lf 10182981046451145187332)) (node (lf 12282388627) (lf 138546786959376) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 864786791067549742) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618513108) (lf 990896933328093234) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 33537050976269) (lf 107212584615960) (lf 8117459195324550135844) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 819738698689380376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810593) (lf 1135020364117164108) (lf 1810593) (lf 1810593)) (node (lf 139105067245757) (lf 1098999268176199772) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 8707754990291166740488) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 878304194132918326) (lf 8707809056576439468082) (lf 88858040197222780681601030)) (node (lf 7047094281) (lf 954848888547278876) (lf 7047094281) (lf 7047094281)) (node (lf 1117024664621465768) (lf 860278797688422412) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 8707709956493916209164) (lf 81000834017446539126980612)) (node (lf 7315365933) (lf 1135043458626453624) (lf 9003002014245277368400) (lf 7315365933)) (node (lf 16174948559) (lf 864791188308672556) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107217) (lf 990882084351082532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893331) (lf 3506553) (lf 7748542319452104507412) (lf 10268893331)) (node (lf 1548437) (lf 1116994970222805008) (lf 1548437) (lf 1548437)) (node (lf 104576584825608357357961242) (lf 8855301946572114755638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693423836756623476) (lf 1062952873400983612) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 121506840682637) (lf 878294296783290396) (lf 9003056033251550101540) (lf 121506840682637)) (node (lf 35738222026781) (lf 9297996766251510611992) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 7896161339924160348238) (lf 1876131) (lf 1876131)) (node (lf 9445872513899808129212) (lf 7748263089678137262088) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 8707854069482969071624) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 927848738507571264) (lf 8560199080687033729084) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 819747494782402600) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 990896930777956364) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3195219) (lf 8560226075896518934540) (lf 11745222791)) (node (lf 1071961176664227982) (lf 837755296490422288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 963875879145439276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896947) (lf 936839988334166054) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268893333) (lf 3539327) (lf 9003056024455457079316) (lf 10268893333)) (node (lf 16577388723) (lf 138546787221520) (lf 16577388723) (lf 16577388723)) (node (lf 1126020317460381850) (lf 9298122885732774887482) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056315) (lf 945866978798223434) (lf 2056315) (lf 2056315))) (node (node (lf 188431) (lf 981891931620196380) (lf 8117504232420335550502) (lf 188431)) (node (lf 139100906021021) (lf 7896134288639582126104) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 9150666042126304673878) (lf 7852630117) (lf 7852630117)) (node (lf 2056383) (lf 8707529810309797806088) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 6936741458422261956616) (lf 1335429)) (node (lf 10805813401) (lf 102265520603180) (lf 8560181056392919564330) (lf 10805813401)) (node (lf 1153027620231151776) (lf 783712100156801052) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 738665109907603464) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3309875) (lf 7674584201973245181964) (lf 2885787659)) (node (lf 1400875) (lf 119859854393420) (lf 8707800060372300988486) (lf 1400875)) (node (lf 61028197556295) (lf 7084387486198430908456) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554573168874) (lf 909832138022010900) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14161207443) (lf 3514795) (lf 8707601874500905631764) (lf 14161207443)) (node (lf 7583637521) (lf 1134999473395925008) (lf 7583637521) (lf 7583637521)) (node (lf 16443482325) (lf 1117010363385823276) (lf 16443482325) (lf 16443482325)) (node (lf 16712114419) (lf 1044940128319766570) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550643867) (lf 117658683621392) (lf 9002812838871671652388) (lf 12550643867)) (node (lf 12953395353) (lf 6862891440528599253016) (lf 12953395353) (lf 12953395353)) (node (lf 121510733455517) (lf 8043744292016778559552) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558125) (lf 1044950575089516626) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 73733) (lf 3440913) (lf 7453331357280361742344) (lf 73733)) (node (lf 10773348923201055662114) (lf 864786796906020910) (lf 7674737345251296985138) (lf 10773348923201055662114)) (node (lf 1035945575865442498) (lf 7822257242551085383708) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751488355205487820840) (lf 945830694914506760) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3408193) (lf 8707628891700623392780) (lf 13624500363)) (node (lf 4094009387) (lf 1135023667417153620) (lf 8117513259410799607882) (lf 4094009387)) (node (lf 1071971074416656526) (lf 9298239969427482083368) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 860280998322323492) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537345173) (lf 3482023) (lf 7305757411287486660628) (lf 10537345173)) (node (lf 133603213598867) (lf 95662612267024) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164807) (lf 8043645202929371578414) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 1098983324385181746) (lf 7986798647) (lf 7986798647))) (node (node (lf 85835946946058649289785356) (lf 878307490654584856) (lf 8560199067492894195748) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 927825091356885016) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752254009504) (lf 1117009263874179148) (lf 140752254009504) (lf 140752254009504)) (node (lf 141304224719085) (lf 1099005865245966440) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 8560199052099731406856) (lf 2617319431)) (node (lf 100617059377319) (lf 954870335600754742) (lf 9003001997752602951730) (lf 100617059377319)) (node (lf 58829979623499) (lf 1134992876326453276) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742795) (lf 860285394758287372) (lf 7315742795) (lf 7315742795))) (node (node (lf 9463480452) (lf 3162443) (lf 7748524300655548481548) (lf 9463480452)) (node (lf 59926403915789) (lf 783709901133381648) (lf 8560280157574954451026) (lf 59926403915789)) (node (lf 63228026216531) (lf 1080963973643681836) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303419347153) (lf 1062954526426628132) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159251) (lf 3375485) (lf 9002920916466635718676) (lf 12282159251)) (node (lf 2007189) (lf 954868679756480528) (lf 2007189) (lf 2007189)) (node (lf 138003542139091) (lf 9150566945342316298294) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 936857580520210502) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730829) (lf 878297595318222876) (lf 7305712385186817523750) (lf 121508719730829)) (node (lf 68723570860061) (lf 7896071238244798824472) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 9298122896727891165262) (lf 1892515) (lf 1892515)) (node (lf 1056863) (lf 9002641686692668473352) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2751537157) (lf 3162407) (lf 9003074032256896827400) (lf 2751537157)) (node (lf 57727112241161) (lf 963877535526600768) (lf 8117513251714218213436) (lf 57727112241161)) (node (lf 59928820162635) (lf 927833887449907240) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478797) (lf 1062926485121654796) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1140973577) (lf 3342675) (lf 9002956940865608237068) (lf 1140973577)) (node (lf 3154485265) (lf 963856087935844368) (lf 3154485265) (lf 3154485265)) (node (lf 6241820755) (lf 1135012667535654956) (lf 6241820755) (lf 6241820755)) (node (lf 16846332147) (lf 990883183862710310) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805780629) (lf 107212852920336) (lf 7674593222366639472676) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 1117005965339246608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 927847081589702720) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 1044946171204460618) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 92369915838504) (lf 8117513239619590307878) (lf 1319063)) (node (lf 16980091037) (lf 8855392002071987912728) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 105012488036360) (lf 7852564517) (lf 7852564517)) (node (lf 1153058960071049406) (lf 6567779555349635563528) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 8117333079141820743688) (lf 1335431)) (node (lf 1319065) (lf 13086851116) (lf 8117504234619358806058) (lf 1319065)) (node (lf 696397) (lf 85767007600668) (lf 696397) (lf 696397)) (node (lf 16040911015) (lf 747672311309844488) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885902347) (lf 3506487) (lf 9002749775282748817420) (lf 2885902347)) (node (lf 90067113590792198824411146) (lf 136352529055820) (lf 8707809067571555745862) (lf 90067113590792198824411146)) (node (lf 100949364644900102929432590) (lf 864783492532666408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211051) (lf 945860935041040404) (lf 7584211051) (lf 7584211051))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 9002758786880050085908) (lf 7748434236364146507923)) (node (lf 11216124835161132335120) (lf 105557411594256) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 1098999269653364884) (lf 1135039055815114796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028069) (lf 1098971775352168490) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627467) (lf 131954482479120) (lf 7748479277853414228004) (lf 12550627467)) (node (lf 1116998272919339160) (lf 8855139800492854706200) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 16980353181) (lf 8855419045659984740416) (lf 16980353181) (lf 16980353181)) (node (lf 68727329235005) (lf 1098993770618060882) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2483200005) (lf 3227925) (lf 8560136001704948105224) (lf 2483200005)) (node (lf 11342749829) (lf 927848737299611694) (lf 9002902918560800620594) (lf 11342749829)) (node (lf 8486466157489704943750) (lf 9297996768450533867548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 1062954524547579912) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143932939) (lf 3547567) (lf 8707664920497642422284) (lf 42333143932939)) (node (lf 24741897609229) (lf 1135024766928781398) (lf 9003002010946742485066) (lf 24741897609229)) (node (lf 5436465229) (lf 95662612267052) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 891817740586237988) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 3228021) (lf 7453376399873705295892) (lf 14295408773)) (node (lf 1466517) (lf 981880382318559248) (lf 1466517) (lf 1466517)) (node (lf 1761433) (lf 1116988373153185838) (lf 1761433) (lf 1761433)) (node (lf 16577880279) (lf 909830485197799484) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736230924) (lf 963859940656201752) (lf 8707800041680603316260) (lf 85837127663781805736230924)) (node (lf 138001260044443) (lf 1116976278525018136) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 1117010363385823308) (lf 876647) (lf 876647)) (node (lf 141304224653501) (lf 5460866824533992112136) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 8560226073697495678984) (lf 10134560903)) (node (lf 127005338427527) (lf 102265520750650) (lf 7674737350748855124028) (lf 127005338427527)) (node (lf 12175256455500821782538) (lf 8855364982673246896156) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040960235) (lf 891817738975625228) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3293515) (lf 9002902897670079692812) (lf 1171471)) (node (lf 7449468971) (lf 963853888912556048) (lf 9003074072938827055186) (lf 7449468971)) (node (lf 12470512451469814947858) (lf 102259682132012) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1085498367919587536) (lf 860280998456541222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026202252887867526) (lf 3506557) (lf 9002947938064399990804) (lf 7896026202252887867526)) (node (lf 16443023509) (lf 1116998268757737488) (lf 16443023509) (lf 16443023509)) (node (lf 138003407855819) (lf 9150449853951027707962) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283625) (lf 990900776048754758) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8117414157133615939724) (lf 878304192388087836) (lf 7453331373773036159014) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 9298023787849274884120) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 8043744303011894837332) (lf 1990851) (lf 1990851)) (node (lf 974943) (lf 6567707497755597504520) (lf 974943) (lf 974943)))) (node (node (node (lf 2751668233) (lf 3309863) (lf 6936642381429482881036) (lf 2751668233)) (node (lf 7046766601) (lf 1080969474624847936) (lf 8560280145480326545468) (lf 7046766601)) (node (lf 59929625469003) (lf 1080956277062205480) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792233005) (lf 1098955282677751820) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907356971112272592904) (lf 3490135) (lf 8707908114877520871436) (lf 82209907356971112272592904)) (node (lf 7583686697) (lf 92361929850896) (lf 7583686697) (lf 7583686697)) (node (lf 5704933397) (lf 138546787221548) (lf 5704933397) (lf 5704933397)) (node (lf 16577880243) (lf 1062940778773078054) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805780617) (lf 10939105296) (lf 9002758795676143108132) (lf 10805780617)) (node (lf 2039991) (lf 1117009263874179088) (lf 2039991) (lf 2039991)) (node (lf 68725718556749) (lf 1080969471202000960) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980598971) (lf 1098989367538212938) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269903) (lf 878304193193394216) (lf 9003056034351061729318) (lf 1269903)) (node (lf 516155) (lf 9150566928849641881624) (lf 516155) (lf 516155)) (node (lf 15638241445) (lf 105014769737770) (lf 15638241445) (lf 15638241445)) (node (lf 8658034801) (lf 7674584199774221926408) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 90119) (lf 2105597) (lf 6272640657369000624136) (lf 90119)) (node (lf 1318945) (lf 963862690173468712) (lf 7453331375972059414570) (lf 1318945)) (node (lf 1564855) (lf 6420223628153316507676) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 127556167467103) (lf 1892455) (lf 1892455))) (node (node (lf 83572078723204) (lf 3326251) (lf 8559955859918876213260) (lf 83572078723204)) (node (lf 15637749927) (lf 113260637044812) (lf 9003074060844199149628) (lf 15637749927)) (node (lf 5436448781) (lf 783718699239850024) (lf 5436448781) (lf 5436448781)) (node (lf 110016824868412175078228012) (lf 860280997248581652) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5570256915) (lf 3490139) (lf 6567779561946705330196) (lf 5570256915)) (node (lf 3020234769) (lf 92364077334544) (lf 3020234769) (lf 3020234769)) (node (lf 7852433429) (lf 1117005965339246636) (lf 7852433429) (lf 7852433429)) (node (lf 2007157) (lf 846770194809847850) (lf 2007157) (lf 2007157))) (node (node (lf 1946378259) (lf 105564055535632) (lf 8117333094534983532580) (lf 1946378259)) (node (lf 16711606425) (lf 1135024762163740688) (lf 16711606425) (lf 16711606425)) (node (lf 12839352759550854397980) (lf 8043708263219759530048) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16846119099) (lf 1044949469739343952) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3211529) (lf 7674647250169005228040) (lf 1335443)) (node (lf 417827) (lf 131948911886371) (lf 8707908131370195288106) (lf 417827)) (node (lf 6912860231) (lf 1080949679992438812) (lf 6912860231) (lf 6912860231)) (node (lf 1908841) (lf 846751503112175624) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3506491) (lf 9002758782482003574796) (lf 10403029131)) (node (lf 129205167055019) (lf 1080977173353726030) (lf 8707908146763358076998) (lf 129205167055019)) (node (lf 114912858267791) (lf 954855485617045544) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 1044916484390510612) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981046451145187346) (lf 3260781) (lf 9002776801278559600660) (lf 10182981046451145187346)) (node (lf 11289920813158002606098) (lf 119852807585808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248573974) (lf 7084387489496965791790) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549861) (lf 936853737799548978) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944730714125) (lf 878287699444989976) (lf 7453376408669798318116) (lf 15944730714125)) (node (lf 32439015923739) (lf 7822176175558769311768) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 963883575726948428) (lf 778319) (lf 778319)) (node (lf 114852675792886373586534460) (lf 1062970471157170268) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 7748524298456525225992) (lf 11074084997)) (node (lf 30239724199943) (lf 1116999921649516590) (lf 8707800049377184710706) (lf 30239724199943)) (node (lf 860241) (lf 9150449837458353291292) (lf 860241) (lf 860241)) (node (lf 9150666052579048063144) (lf 666609717040283660) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42334217707533) (lf 3342661) (lf 7748479264659274694668) (lf 42334217707533)) (node (lf 3020201997) (lf 1135026965952036954) (lf 8560235120479169036368) (lf 3020201997)) (node (lf 7583965261) (lf 1116988373152940076) (lf 7583965261) (lf 7583965261)) (node (lf 7584161873) (lf 945860936114782244) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691192343) (lf 3408249) (lf 8707754996888236507156) (lf 3691192343)) (node (lf 16443138213) (lf 1080963973643681808) (lf 16443138213) (lf 16443138213)) (node (lf 136353804877976) (lf 7822257256844736544822) (lf 136353804877976) (lf 136353804877976)) (node (lf 9150697582724241866934) (lf 990895278490615868) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88521223348365) (lf 1116999920173121560) (lf 8707854084876131860516) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 837753098675372056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1117024657037197388) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131228) (lf 7305541231908302716936) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 8707809033486695284744) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 105564055633984) (lf 9002902924058358759484) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 9298122869240100470812) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 936825694683004940) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3457359) (lf 9002920912068589207564) (lf 5301985295)) (node (lf 855780147877691534) (lf 756690501989793808) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 105558217064492) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 909832139229970470) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261025489527685140) (lf 3441023) (lf 8707854076080038838292) (lf 1261025489527685140)) (node (lf 11437512784544503578646) (lf 119852807847952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 9150539925943575281722) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018089) (lf 1098987168514957382) (lf 17249018089) (lf 17249018089))) (node (node (lf 778273) (lf 927848736091652124) (lf 8707755006783841157158) (lf 778273)) (node (lf 139101174472891) (lf 1080947480969445400) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 8855419057754612645974) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 7748299118475156291592) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1106053) (lf 2105585) (lf 8560036922513145774088) (lf 1106053)) (node (lf 2214797329) (lf 95668450738220) (lf 8707709972986590625834) (lf 2214797329)) (node (lf 11806492703664705601568) (lf 7822176177757792567324) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798631) (lf 630578720997998600) (lf 7986798631) (lf 7986798631))) (node (node (lf 92369178402948) (lf 3195187) (lf 6936714439023520940044) (lf 92369178402948)) (node (lf 128104447385737) (lf 117658683621452) (lf 9002920943954426413126) (lf 128104447385737)) (node (lf 1695823) (lf 9150368779262130241576) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 846758100181942292) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013707411) (lf 3277149) (lf 7748371182666264117268) (lf 12013707411)) (node (lf 7583670289) (lf 981877083783626768) (lf 7583670289) (lf 7583670289)) (node (lf 134705007206611) (lf 1117009263874179116) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724918087124272316500) (lf 945860936517435434) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107389979) (lf 113262784528400) (lf 7674647265562168016932) (lf 6107389979)) (node (lf 1384601) (lf 1135039055815114768) (lf 1384601) (lf 1384601)) (node (lf 16980353243) (lf 8855392024062220468288) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084829) (lf 1098992666073096272) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 872488965) (lf 3293453) (lf 8707664918298619166728) (lf 872488965)) (node (lf 1466531) (lf 878301994572759086) (lf 8560136024794692288562) (lf 1466531)) (node (lf 12027736550504854511622) (lf 7822239228152575868956) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66528037642281) (lf 936853734980976648) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3277117) (lf 7674611223571009454092) (lf 13624270987)) (node (lf 1053944578863022218) (lf 981901280086278228) (lf 8560226109981379395658) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 8855364989270316662824) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 1098959680724262932) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268876947) (lf 3375473) (lf 8117369114535909539860) (lf 10268876947)) (node (lf 12550824083) (lf 819750793317302288) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 7600923345159537033262) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 1044940128856637490) (lf 2023543) (lf 2023543))) (node (node (lf 51129237020685) (lf 783715955561054232) (lf 8560181053094384680996) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 837753097467297816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2105553) (lf 963886874261880908) (lf 2105553) (lf 2105553)) (node (lf 139105067180253) (lf 1098999263142862940) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 738671712145571973) (lf 3522841) (lf 9002902895471056437256) (lf 738671712145571973)) (node (lf 88859811120685952419553314) (lf 878307492667850806) (lf 9002956961756329164850) (lf 88859811120685952419553314)) (node (lf 1477237857751449608) (lf 963856087936237596) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1117024664621449384) (lf 747674510333100044) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 81000834017453136196747268) (lf 3342663) (lf 9002857861673805905932) (lf 81000834017453136196747268)) (node (lf 7315234829) (lf 702645106632753168) (lf 8707908152260916215888) (lf 7315234829)) (node (lf 16107839694) (lf 100060658843692) (lf 16107839694) (lf 16107839694)) (node (lf 132507192074449) (lf 1044940127917113380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893319) (lf 3539321) (lf 8117477200926966628372) (lf 10268893319)) (node (lf 2007229) (lf 1135009369000722448) (lf 2007229) (lf 2007229)) (node (lf 104576584825608357357895706) (lf 9298023804341949300790) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1693419988264583272) (lf 1098983325056270396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 103914386137229) (lf 89620667007004) (lf 9003074047650059616292) (lf 103914386137229)) (node (lf 68723839311931) (lf 864774696439644184) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 8043735292514105196622) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 8117197971152999383048) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122313) (lf 3260709) (lf 9003001974662858768392) (lf 1122313)) (node (lf 57727112241189) (lf 954868685058244672) (lf 8707773033276978577468) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 837761893560320040) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 990868890211549196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706439) (lf 3227987) (lf 8707800028486463782924) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 864776894657298448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206032956583854226) (lf 981890277923356716) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 945860936248999974) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893321) (lf 113262784528419) (lf 9003074038853966594068) (lf 10268893321)) (node (lf 12282290327) (lf 954876376337989648) (lf 12282290327) (lf 12282290327)) (node (lf 1810525) (lf 8855419042361449857082) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 990902981514461258) (lf 8389615723) (lf 8389615723))) (node (node (lf 778263) (lf 1080971123422527516) (lf 8560226090190170095654) (lf 778263)) (node (lf 12953559197) (lf 8043708241229526974488) (lf 12953559197) (lf 12953559197)) (node (lf 893029) (lf 9298239994716249522262) (lf 893029) (lf 893029)) (node (lf 2023663) (lf 9002677715489687502856) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7305676339897124077576) (lf 1597573)) (node (lf 12953329821) (lf 105564055535660) (lf 8707755008982864412714) (lf 12953329821)) (node (lf 1630403) (lf 819740897712635932) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 860277697908342792) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 3326259) (lf 8117306059743079727116) (lf 5033271307)) (node (lf 32438747504683) (lf 131952334995532) (lf 9002947965552190685254) (lf 32438747504683)) (node (lf 61028197523471) (lf 7822257249148155150376) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554371817700) (lf 909808494965243924) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12013756563) (lf 3162467) (lf 9002749779680795328532) (lf 12013756563)) (node (lf 7583834129) (lf 95660598984720) (lf 7583834129) (lf 7583834129)) (node (lf 14832803989) (lf 1135024762163740716) (lf 14832803989) (lf 14832803989)) (node (lf 139104664576213) (lf 1044928579018416170) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 117660831105040) (lf 7305757420083579682852) (lf 14698127515)) (node (lf 16711688361) (lf 7084252369413516525592) (lf 16711688361) (lf 16711688361)) (node (lf 139103053766813) (lf 8855401031261475225664) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558077) (lf 1044950569250971730) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 7674692286165279014920) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 878307492130979886) (lf 8117459203021131530290) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 7896044218846057807900) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803303) (lf 990866691188293640) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 9002776796880513089548) (lf 7453250302387237781643)) (node (lf 3020251149) (lf 981902379597906006) (lf 8707809069770579001418) (lf 3020251149)) (node (lf 1071971074416623758) (lf 819750793317302316) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911023) (lf 860285396368900132) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876933) (lf 3506545) (lf 8560136008302017871892) (lf 10268876933)) (node (lf 8929061901273685835922) (lf 927837185984806928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108003719927611542) (lf 8855301942174068244526) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 891817742196850748) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 89620398833688) (lf 8707773020082839044132) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 954846689523761176) (lf 138001394393243) (lf 138001394393243)) (node (lf 843877) (lf 1135023662652096588) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 1099005860212703327) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 8707773004689676255240) (lf 4764803079)) (node (lf 96218610196615) (lf 981891933365026870) (lf 8707908135768241799218) (lf 96218610196615)) (node (lf 50032947060747) (lf 7822347314543632957468) (lf 50032947060747) (lf 50032947060747)) (node (lf 7315742763) (lf 801717705861644300) (lf 7315742763) (lf 7315742763))) (node (node (lf 10470137994) (lf 3195211) (lf 8117459182130410602508) (lf 10470137994)) (node (lf 59927477723149) (lf 837753097467133968) (lf 8707854110164899299410) (lf 59927477723149)) (node (lf 50033618214931) (lf 1116992771199516716) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303419314385) (lf 1062939679261450276) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429642899) (lf 3391869) (lf 7748569341049868779540) (lf 14429642899)) (node (lf 12684927125) (lf 963875879145439248) (lf 12684927125) (lf 12684927125)) (node (lf 138003542139083) (lf 864793388137316410) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130805) (lf 945864786217418822) (lf 16712130805) (lf 16712130805))) (node (node (lf 6936696433977169445004) (lf 819744752848519196) (lf 8117369124431514189862) (lf 6936696433977169445004)) (node (lf 35738221912093) (lf 8043645190834743672856) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 9150566958536455831630) (lf 1990891) (lf 1990891)) (node (lf 1007735) (lf 6051198663690790535176) (lf 1007735) (lf 1007735)))) (node (node (node (lf 22541666230281) (lf 3211559) (lf 6051198665889813790732) (lf 22541666230281)) (node (lf 2751766537) (lf 981890282822516800) (lf 8560235109484052758588) (lf 2751766537)) (node (lf 6241755211) (lf 954855485616783400) (lf 6241755211) (lf 6241755211)) (node (lf 68727060930637) (lf 1062954524816015372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140957193) (lf 3359063) (lf 8560280119092047478796) (lf 1140957193)) (node (lf 7583686701) (lf 1080949679992307728) (lf 7583686701) (lf 7583686701)) (node (lf 64327672045651) (lf 116553870311468) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 1044940128051331110) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805780629) (lf 92369915805712) (lf 8117315080136474017828) (lf 10805780629)) (node (lf 1581239) (lf 963886874261880848) (lf 1581239) (lf 1581239)) (node (lf 68725718605901) (lf 954868679756578880) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 1062960575552520266) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 783718705078321192) (lf 8560280133385698639910) (lf 1319055)) (node (lf 1135012671898730652) (lf 8043744270026546003992) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 827429) (lf 105012756471820) (lf 827429) (lf 827429)) (node (lf 8658067577) (lf 6936714436824497684488) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 8560054936911655288840) (lf 1597575)) (node (lf 1581217) (lf 113260637044780) (lf 8560226092389193351210) (lf 1581217)) (node (lf 827469) (lf 927827290380140572) (lf 827469) (lf 827469)) (node (lf 16577781959) (lf 860285394489851912) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033385995) (lf 3522871) (lf 6936723446222775697420) (lf 5033385995)) (node (lf 90068884532267570048622626) (lf 138551552344140) (lf 9002956972751445442630) (lf 90068884532267570048622626)) (node (lf 114912858300615) (lf 7600923341861002149928) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 945837291984273428) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 3342691) (lf 6567806583544469602324) (lf 1220629)) (node (lf 1466419) (lf 5100634128) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1135043453861691436) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 860290894866645042) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111115) (lf 136352529055760) (lf 8117414159328276348964) (lf 14698111115)) (node (lf 1531963) (lf 9297861658262689251352) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 9150666030031676768320) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 1098993765584724050) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 172037) (lf 3277077) (lf 8707709954294892953608) (lf 172037)) (node (lf 15369314469) (lf 954870335063883822) (lf 8560199075189475590194) (lf 15369314469)) (node (lf 663623) (lf 864776895462899740) (lf 663623) (lf 663623)) (node (lf 132506789388457) (lf 1062924286098661384) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944059559941) (lf 3178821) (lf 9002812825677532119052) (lf 15944059559941)) (node (lf 59926403964965) (lf 1080983768276009050) (lf 8707908148962381332554) (lf 59926403964965)) (node (lf 44535523155985) (lf 927837185984806956) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584194665) (lf 891802892548751396) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822122132367603810436) (lf 3277173) (lf 7674737328758622568468) (lf 7822122132367603810436)) (node (lf 2007219) (lf 1080959575597105168) (lf 2007219) (lf 2007219)) (node (lf 16711868569) (lf 8855392014166615818286) (lf 16711868569) (lf 16711868569)) (node (lf 16577880247) (lf 936853738470637628) (lf 16577880247) (lf 16577880247))) (node (node (lf 86322065875085) (lf 963877532842246168) (lf 9002947946860493013028) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 1134990677302935576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1135024762163740748) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 6051162634893771505672) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 8707800026287440527368) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 107214866579514) (lf 7748524327043827548220) (lf 6715398561535624495238)) (node (lf 12175328513094859710474) (lf 9150539909450900865052) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16846266603) (lf 891789698409218060) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 3342667) (lf 7674755338759085572108) (lf 3154255887)) (node (lf 3154436111) (lf 981868287690473488) (lf 9003056064037875679324) (lf 3154436111)) (node (lf 12470512453668838203410) (lf 954865381221548076) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1153054011731837136) (lf 860285396503117862) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1253401) (lf 3539325) (lf 8117513229723985657876) (lf 1253401)) (node (lf 1098981675118133396) (lf 1135012667535654928) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 120410684874907) (lf 9298023806540972556346) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018101) (lf 1044943978019749958) (lf 17249018101) (lf 17249018101))) (node (node (lf 8117414155484147122316) (lf 864780749122306076) (lf 7674692302657953431590) (lf 8117414155484147122316)) (node (lf 11658900734477227884572) (lf 927825091357147160) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990819) (lf 8855401042256591503444) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 6936642379230459625480) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 79790579942186610048679940) (lf 3162411) (lf 7453151215494289850380) (lf 79790579942186610048679940)) (node (lf 11342766245) (lf 1080971125838446656) (lf 8707854098070271393852) (lf 11342766245)) (node (lf 51132458688525) (lf 1116985074618040360) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630988) (lf 860277698713649172) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1204243) (lf 3539287) (lf 9003056020057410568204) (lf 1204243)) (node (lf 4362461201) (lf 783718697226534928) (lf 4362461201) (lf 4362461201)) (node (lf 64327135158293) (lf 954876376337989676) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 1098983323579875366) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805780617) (lf 13086588944) (lf 6936741473815424745508) (lf 10805780617)) (node (lf 12953510057) (lf 1135023662652096528) (lf 12953510057) (lf 12953510057)) (node (lf 51132995575837) (lf 1116998268757835840) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846315739) (lf 945870283775557712) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564827) (lf 864783498371137576) (lf 7305712387385840779306) (lf 1564827)) (node (lf 516151) (lf 9298140881439586730008) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 105015306608690) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 8117306057544056471560) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155655) (lf 17249050817) (lf 6567788562548890320904) (lf 155655)) (node (lf 2214830105) (lf 963877533915988008) (lf 7674692304856976687146) (lf 2214830105)) (node (lf 1564847) (lf 6862945485923151052828) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 129755190755423) (lf 7047274567) (lf 7047274567))) (node (node (lf 92368171745412) (lf 3211569) (lf 8707529812508821061644) (lf 92368171745412)) (node (lf 128104447402121) (lf 113262784528460) (lf 7748542346939895201862) (lf 128104447402121)) (node (lf 7315628109) (lf 7600842277067709333544) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623227781164) (lf 765693306889125908) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5570453523) (lf 3539291) (lf 6936714443421567451156) (lf 5570453523)) (node (lf 7583670313) (lf 927833887449874448) (lf 7583670313) (lf 7583670313)) (node (lf 14832804051) (lf 1135020364117164076) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867093) (lf 909832139498405930) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946378251) (lf 107215269134352) (lf 8560054952304818077732) (lf 1946378251)) (node (lf 1581225) (lf 1080983764853276688) (lf 1581225) (lf 1581225)) (node (lf 12839492372788972978204) (lf 8855365002464456196160) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9298289549712696230074) (lf 1062963874087403600) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597587) (lf 3457291) (lf 7748434226463977652232) (lf 1597587)) (node (lf 1351843) (lf 136350381572140) (lf 9003056036550084984874) (lf 1351843)) (node (lf 5302181895) (lf 1116978477548273692) (lf 5302181895) (lf 5302181895)) (node (lf 8121032807) (lf 891817738707189768) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476770955) (lf 3522875) (lf 6936741460621285212172) (lf 11476770955)) (node (lf 837765199679471754) (lf 1117005970372755534) (lf 9003056051943247773766) (lf 837765199679471754)) (node (lf 131405532717255) (lf 1080956277062467624) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 1062954525352886292) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981044251920580612) (lf 3309933) (lf 7305712375291212873748) (lf 10182981044251920580612)) (node (lf 11289920815357025861650) (lf 131948911886352) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430134471) (lf 7822257252446690033710) (lf 14430134471) (lf 14430134471)) (node (lf 16980549845) (lf 936846585403932722) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537051025429) (lf 878294296514854936) (lf 7674737337554715590692) (lf 33537051025429)) (node (lf 67623924949035) (lf 8855193843688383250456) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810641) (lf 981897974504865868) (lf 1810641) (lf 1810641)) (node (lf 139105067245805) (lf 1062970465587028060) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 8117459179931387346952) (lf 10000375941)) (node (lf 56628540203047) (lf 1135002774548742190) (lf 9002947954557074407474) (lf 56628540203047)) (node (lf 663561) (lf 9298023790048298139676) (lf 663561) (lf 663561)) (node (lf 1080992019110461608) (lf 860277698176778252) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42334217805837) (lf 3162439) (lf 8117414146134136815628) (lf 42334217805837)) (node (lf 7315234853) (lf 1117024662070427760) (lf 9002956978249003581520) (lf 7315234853)) (node (lf 5436448785) (lf 1135002771930857516) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991999184976) (lf 945846088077295652) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838675991) (lf 3424633) (lf 9002902902068126203924) (lf 5838675991)) (node (lf 16443138197) (lf 864793387331960848) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 864791189114060854) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 1044940129527726140) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 1135014318682636312) (lf 9003001990056021557284) (lf 121506840682645)) (node (lf 1548349) (lf 8043618169236979400728) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1135039055815114828) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 7453115184498247565320) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 9002956938666584981512) (lf 13355901063)) (node (lf 1384489) (lf 107215269232704) (lf 7674755365147364638780) (lf 1384489)) (node (lf 1053962173398212802) (lf 9298275991627431346204) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 945860934504169484) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 3490127) (lf 7748569336651822268428) (lf 11745222795)) (node (lf 1071961176664260774) (lf 85764859985936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 927847081589604396) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 909818390569893926) (lf 7852679251) (lf 7852679251))) (node (node (lf 1261025489527685128) (lf 3473791) (lf 9003001981259928535060) (lf 1261025489527685128)) (node (lf 11437512784544503480342) (lf 131948912148496) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1126020867820241050) (lf 9298113878533520130106) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105593) (lf 936859785985917002) (lf 2105593) (lf 2105593))) (node (node (lf 221207) (lf 954870333855924252) (lf 9002902911963730853926) (lf 221207)) (node (lf 12685107357) (lf 1116976278525280280) (lf 12685107357) (lf 12685107357)) (node (lf 860261) (lf 9150566962934502342742) (lf 860261) (lf 860261)) (node (lf 2056439) (lf 8117233999950018412552) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138821) (lf 17248952513) (lf 8707610875103090622472) (lf 1138821)) (node (lf 4362346521) (lf 107214061027372) (lf 7674737340853250474026) (lf 4362346521)) (node (lf 12953559201) (lf 8855193845887406506012) (lf 12953559201) (lf 12953559201)) (node (lf 6912794663) (lf 860268901815189512) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3227955) (lf 7305649320498383061004) (lf 1138699)) (node (lf 15637749897) (lf 117660831105100) (lf 7748569368537659473990) (lf 15637749897)) (node (lf 44535523139655) (lf 9297942731852075089960) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063399416036) (lf 891817739512496148) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161191059) (lf 3342685) (lf 8117306064141126238228) (lf 14161191059)) (node (lf 4362412049) (lf 1080956277062172688) (lf 4362412049) (lf 4362412049)) (node (lf 121510330785941) (lf 1135023662652096556) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936101522781798484) (lf 990896932791222314) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537361555) (lf 116559171977232) (lf 8560090981101837107236) (lf 10537361555)) (node (lf 2039977) (lf 1135043453861691408) (lf 2039977) (lf 2039977)) (node (lf 14832853149) (lf 9150539929242110165056) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084797) (lf 990907379560972370) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 9002812823478508863496) (lf 1409359877)) (node (lf 1351717) (lf 837765199141748782) (lf 8707709977384637136946) (lf 1351717)) (node (lf 127008023109831) (lf 7084387479601361141788) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161833) (lf 936823495659749384) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476885643) (lf 3350935) (lf 8117333081340843999244) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 1080980471888609364) (lf 8707800062571324244042) (lf 8633913991695749628042)) (node (lf 1071971074416656582) (lf 9298113868637915480104) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040943823) (lf 860278799299035172) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312403) (lf 3441009) (lf 8560090972305744085012) (lf 10537312403)) (node (lf 16308986035) (lf 837765192095219728) (lf 16308986035) (lf 16308986035)) (node (lf 14430036119) (lf 7822284274044454305838) (lf 14430036119) (lf 14430036119)) (node (lf 8121147479) (lf 1044932977064927282) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569877) (lf 878304192119652376) (lf 8707755005684329529380) (lf 51131384569877)) (node (lf 103916399648939) (lf 864774695634173976) (lf 103916399648939) (lf 103916399648939)) (node (lf 1712289) (lf 981901273039798348) (lf 1712289) (lf 1712289)) (node (lf 139105067180221) (lf 1062977068226936936) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1105927) (lf 3375389) (lf 7674755336560062316552) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 100066497495094) (lf 8560280139982768406578) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1080949679992700956) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 860280996711710732) (lf 1925227) (lf 1925227))) (node (node (lf 85771370446980) (lf 3375433) (lf 7453376395475658784780) (lf 85771370446980)) (node (lf 33538124849165) (lf 756688302966505488) (lf 9003056057440805912656) (lf 33538124849165)) (node (lf 1728595) (lf 954863182198259756) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 1044925280483532836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282175639) (lf 3187075) (lf 8560199058696801173524) (lf 12282175639)) (node (lf 1351829) (lf 105558217064464) (lf 1351829) (lf 1351829)) (node (lf 104576584825607806998102042) (lf 1135007169977614390) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1693423836756623464) (lf 909835989198389318) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 121506572181645) (lf 107212853051420) (lf 6936741474914936373286) (lf 121506572181645)) (node (lf 33539064438813) (lf 7600923333064909127704) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 8043744299713359953998) (lf 1990887) (lf 1990887)) (node (lf 9445872510601273245884) (lf 8559919828922833928200) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1140924423) (lf 3309861) (lf 8707908112678497615880) (lf 1140924423)) (node (lf 2751782921) (lf 954870336271843392) (lf 8560226102284798001212) (lf 2751782921)) (node (lf 8634058124478159274122) (lf 864783491727196200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 1044940126306500620) (lf 1941613) (lf 1941613))) (node (node (lf 13892968591) (lf 3277139) (lf 9002947933666353479692) (lf 13892968591)) (node (lf 3154485289) (lf 85767007469584) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056095482002) (lf 1080969471201902636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 945847187588923430) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893321) (lf 107212584452112) (lf 6936723459416915230756) (lf 10268893321)) (node (lf 16577388711) (lf 963883575726948368) (lf 16577388711) (lf 16577388711)) (node (lf 51133398294605) (lf 9150566947541339553850) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615707) (lf 990902975072010314) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614215221262) (lf 1116999920441557020) (lf 8707800042780114944038) (lf 86441664369572614215221262)) (node (lf 16980123837) (lf 8855364980474223640600) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 9150666044325327929434) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 6125057697579801018376) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 7453250292487068925960) (lf 1138823)) (node (lf 1319069) (lf 107215269134380) (lf 8707773023381373927466) (lf 1319069)) (node (lf 1663171) (lf 837755296490553372) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 738665112055087112) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3359031) (lf 8560027917512914272268) (lf 2885804043)) (node (lf 32438747488267) (lf 131954482479180) (lf 8117513257211776352326) (lf 32438747488267)) (node (lf 100949364644900102929465414) (lf 8855274917277769089064) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554573168868) (lf 936853735786283028) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14161240211) (lf 3228003) (lf 6567788569145960087572) (lf 14161240211)) (node (lf 11216124835161132335144) (lf 100059182366736) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16443416725) (lf 1117012562409111596) (lf 16443416725) (lf 16443416725)) (node (lf 16980549875) (lf 1062954526829281322) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627475) (lf 119859854393360) (lf 7453331372673524531236) (lf 12550627475)) (node (lf 16711688345) (lf 702645109854011416) (lf 16711688345) (lf 16711688345)) (node (lf 16980353237) (lf 9150548936441364922432) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366109) (lf 1062964973599031378) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483134469) (lf 3490065) (lf 7748479262460251439112) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 95668450983982) (lf 8560181060790966075442) (lf 10773348921001831055364)) (node (lf 1035941177349128326) (lf 8855274910680699322396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789404841) (lf 1044940126038065160) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3506497) (lf 7453286323483111211020) (lf 1155085)) (node (lf 7315234859) (lf 1080981571400237142) (lf 8560280153176907939914) (lf 7315234859)) (node (lf 1071970524325265550) (lf 837765192095219756) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 801730900001177636) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537312389) (lf 3539313) (lf 8707709960891962720276) (lf 10537312389)) (node (lf 1548467) (lf 954858784151683088) (lf 1548467) (lf 1548467)) (node (lf 1761493) (lf 9150449847353957941294) (lf 1761493) (lf 1761493)) (node (lf 16712130803) (lf 891816086688284732) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280076) (lf 107212584878104) (lf 8117504231320823922724) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 963853888912719896) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 981902372551442508) (lf 876645) (lf 876645)) (node (lf 141304224719037) (lf 1099008064269221996) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 9002920909869565952008) (lf 4765048839)) (node (lf 127005338443943) (lf 864793393975787578) (lf 9003056040948131495986) (lf 127005338443943)) (node (lf 58829040082955) (lf 7896134290838605381660) (lf 58829040082955) (lf 58829040082955)) (node (lf 8255266891) (lf 860290892316508172) (lf 8255266891) (lf 8255266891))) (node (node (lf 85771370446980) (lf 3244363) (lf 8560181039900245147660) (lf 85771370446980)) (node (lf 1433647) (lf 864774695634010128) (lf 9003002015344788996178) (lf 1433647)) (node (lf 12470512453668972429395) (lf 1135007169977434156) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 9445818464107210014928) (lf 1098983323445657636) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642887) (lf 3416479) (lf 8560226080294565445652) (lf 14429642887)) (node (lf 16443220133) (lf 981890277923356688) (lf 16443220133) (lf 16443220133)) (node (lf 121510733373595) (lf 7822284280641524072506) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130793) (lf 945864779774967878) (lf 16712130793) (lf 16712130793))) (node (node (lf 8117288054694580748428) (lf 878301993364799516) (lf 9002812839971183280166) (lf 8117288054694580748428)) (node (lf 68723839311917) (lf 8855301930079440338968) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 9298140911126400680014) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 6124985639985762959368) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1677860873) (lf 3227943) (lf 6272559594774731063308) (lf 1677860873)) (node (lf 7046766629) (lf 981891934036115520) (lf 8707809062073997606972) (lf 7046766629)) (node (lf 7315497035) (lf 963862685005742120) (lf 7315497035) (lf 7315497035)) (node (lf 68727060930605) (lf 1062926485121916940) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957261) (lf 3424599) (lf 8707854071681992327180) (lf 5435957261)) (node (lf 4362461225) (lf 1116978477548142608) (lf 4362461225) (lf 4362461225)) (node (lf 51132995624981) (lf 131948912148524) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 1044926379995160614) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876937) (lf 107213658325008) (lf 8560036937906308562980) (lf 10268876937)) (node (lf 1499305) (lf 981901273039798288) (lf 1499305) (lf 1499305)) (node (lf 51133398229021) (lf 963875879145537600) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599019) (lf 1062960569982378058) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 819747502097350696) (lf 9003001991155533185062) (lf 1564833)) (node (lf 1564735) (lf 8855401009271242670104) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 105013293342740) (lf 15906709733) (lf 15906709733)) (node (lf 8658067569) (lf 7305649318299359805448) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 8707628889501600137224) (lf 1204363)) (node (lf 303139) (lf 113262784528428) (lf 8707800044979138199594) (lf 303139)) (node (lf 1459221260487196676) (lf 954848888547016732) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16577781927) (lf 801715506838388744) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3359035) (lf 7453232280287582666764) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 954876383787122766) (lf 8560280150977884684358) (lf 90068884478223274941366282)) (node (lf 131405666967755) (lf 7822284270745919422504) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 990896931314827284) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190542357) (lf 3211625) (lf 7453250299084138692628) (lf 46731190542357)) (node (lf 32439284424723) (lf 113254932512784) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248672326) (lf 7084369475098456277038) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114405) (lf 891817741525762098) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698373275) (lf 138549404860432) (lf 8560136017098110894116) (lf 14698373275)) (node (lf 33539064487979) (lf 756688303235072024) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 9298239982621621616704) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658419804) (lf 1044956072647655516) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 303109) (lf 3293461) (lf 9002857859474782650376) (lf 303109)) (node (lf 1026913085091496068) (lf 981891932828155950) (lf 8707773027779420438578) (lf 1026913085091496068)) (node (lf 860231) (lf 7822284264148849655836) (lf 860231) (lf 860231)) (node (lf 136904835899561) (lf 1098983321566609416) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 24740152582149) (lf 3227973) (lf 7305757406889440149516) (lf 24740152582149)) (node (lf 59927477723179) (lf 1080983770423492698) (lf 9003056054142271029322) (lf 59927477723179)) (node (lf 7583965263) (lf 954858784151683116) (lf 7583965263) (lf 7583965263)) (node (lf 8657969261) (lf 909832139095752740) (lf 8657969261) (lf 8657969261))) (node (node (lf 1237015) (lf 3309941) (lf 7748524305053594992660) (lf 1237015)) (node (lf 12685041829) (lf 1116988373152940048) (lf 12685041829) (lf 12685041829)) (node (lf 2040021) (lf 9150566940944269787182) (lf 2040021) (lf 2040021)) (node (lf 16577781975) (lf 936852082962071612) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230805) (lf 981891931351760920) (lf 8117513238520078680100) (lf 121506572230805)) (node (lf 9224227824150620029098) (lf 7084333434206809341976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 1080983764853276748) (lf 942187) (lf 942187)) (node (lf 139104664527037) (lf 6272523563778688778248) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 9002947931467330224136) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 927848738104918074) (lf 8117459208518689669180) (lf 8486322024707362447522)) (node (lf 12175328519691929477130) (lf 9298113862040845713436) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 15906726091) (lf 909832137485139980) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3359055) (lf 8117477196528920117260) (lf 5301739535)) (node (lf 96218744414351) (lf 1080947480969019408) (lf 9003074078436385194076) (lf 96218744414351)) (node (lf 12470512453668972421138) (lf 1080966172666970156) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1153054011731804368) (lf 860290894061338662) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13745439023113) (lf 3359103) (lf 8560235087493820203028) (lf 13745439023113)) (node (lf 1499191) (lf 113254932774928) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 963872580610654266) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712114409) (lf 1044943972181205062) (lf 16712114409) (lf 16712114409))) (node (node (lf 8117414157133615890572) (lf 878307490923020316) (lf 8560136018197622521894) (lf 8117414157133615890572)) (node (lf 11658900736126696652828) (lf 954846689524023320) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 8929278100447367282850) (lf 8855419056655101018196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 7305577260705321746440) (lf 2105595) (lf 2105595)))) (node (node (node (lf 92919001325703) (lf 3195179) (lf 7674512144379207122956) (lf 92919001325703)) (node (lf 92919941079177) (lf 1116998271643877440) (lf 9003002003250161090620) (lf 92919941079177)) (node (lf 59928551710733) (lf 1134999473395957800) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630956) (lf 738671709124853780) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 3359067) (lf 9003074034455920082956) (lf 3422724115)) (node (lf 7583834159) (lf 819747494782369808) (lf 7583834159) (lf 7583834159)) (node (lf 7852499029) (lf 963883575726948396) (lf 7852499029) (lf 7852499029)) (node (lf 16846315699) (lf 1098969576328912934) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319065) (lf 95668450738192) (lf 7305676355290286866468) (lf 1319065)) (node (lf 16711688375) (lf 981902372551442448) (lf 16711688375) (lf 16711688375)) (node (lf 68725718556701) (lf 1135012667535753280) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315707) (lf 945870277333106768) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237135) (lf 878307491728326696) (lf 8560090984400371990570) (lf 1237135)) (node (lf 516143) (lf 9150666008041444212760) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 105015977697340) (lf 15906676901) (lf 15906676901)) (node (lf 8657969217) (lf 8560027915313891016712) (lf 8657969217) (lf 8657969217)))))))
set_option maxRecDepth 524288 in
private def p38070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100c085530b8b2a4c2a173c40705cd0bb620382ec854f08ac15342ab84560aaa154c22b055111be20b846e88d3105c2344467882e119a1b9c40506e5139e20c84e6878b100c1e243bf88060efa1dec4030779098e114826284bf08a412f426584520992156c22b05594bfe05592fe89df106427744e9883213a212ec22904b910e620a8438866b08b419a42af84560aba21dc415087510de20a8436886710542194435882a10d2235c41708d511b620b846c89db106427652f9882e4be2a0cc5ff27214f2611593c887e308541f8468784521a1aa0bc0ff064a4e7409448479292211a42ec85d03dd23ee48988fa9133252444c54158d5a1b62a09c8c3127d504610a8412a81f20fc49f540d80c25014130540b8d121a2c2ef5409833a4c62a03c22d0ef61dd419a540581d6039c0145403802a172406c5401860a0c1c5ac44eb883213aa9ffc2270c2e4e5c0068262a7fb082c1e5818903694fee2fb864890b322ec42c53f9831a1dcc268854aa7ef1dec1df53f58c2e19229f9c6a90d4e177a9f8c18f0051251e4a48946a7df4fbc9f881af03623eea9f8cfe703563f329f7cfdd1f8606b481c50e588ee122c87253eda2ce13ec96b52798fc21f9c3e244eb8e0213aa89cd13909f649e2275c11909d54fae86284fb20f54fa620b866b0bbd0f0620183c0a7cf011402e8082910b22bc44253e5821e13b29f1d3df27c3017413153df8c3e186c3f94325844a0c929eec3011a6d4f6e20c810f09d546fe3bd83c0a21f46fc88684f3221d46fe28084fb237d4f666be8c51079635829ebc41909d54f56021817701114f4e20a8615086d4f4686d90e5091e43ba9e7c2290c2e097a1e1c40307854f36201877b07854f2e0c981daa79319ac05982ac85d7101c17550b3a166429c15b90caa1670b2c15990b2a5fb0b2497e53c785ce4f1635a86b10bbd4f0e9e193c508ee43da9e2c4752787438c24390dea7831fdc3d048238cb2208c9de53bf80724eea9dec223013e0a829ddc5ed083d230e48888c2a773040401d84fd265e4ede9958126907f244441f53b5891206b499a936d27672314420c8af10814ec683084f920d94ebe24384891fa14eb62e685cf0f0d4eae2e285c70f0d4c163109304a75317dc30b823ea74f1fac3f487e704b20dcc0ff82eca74b204410e841287e30fc44038412a7471fe420653678bd600c49b353a18bd61e64342539f923e219a9cec88b1071200611f88010fe54e6e04f829e9117253c4455399823213ba1b2c3fd06c94e5e2fd80d8a72b105403180ef08754e4e2fd9391809203629c7c0a908d14e360aa938b8052063c101485192ae214211fc7770eea177a06cc227047d035606a800f01b109861148260a71302a4235530584524c129c3d38708f211dc8765387a55e122c86e53858cce11ac233802127071df42ef538183161532986c0ef26194dfe054846ca6fb1df42718566a6f741742458fc8a6f3121c24490eca6ef43a424592c8a6eb17dc32f8690a6e7011c0848028a6e31dcc0c683aaa6df100c3c186a70fe5077e20187850fe507760ee81f103bd4d462e093510d094db628280ff02514dae2f48236904b21a44a88824a6d31ab436e5367843e4d961688238a6c7087c4338236a6c31dec3f9535f83a6035a9aec92310d54d6e47a896110854d6613c8234a6af1f0c349535584ee0ac411a53538b92170c21b53519242253c48a534f8f2e140c387534d843e00dc1698238a69707442cf53498ca61a029a3c65505821a029a2c0cf268706f40e28202a6830ec4101533f917e248e4a08922a67b0724067533b8f321c3a40fc81f127a1c3a469c8d3129e22f299cc6bb09994cde469894f10cd4cd62f8803d0a0a107a999c6cf0d921fca998c4fd020204a2997c5f304714cb6094932b90da20f6495883c8eb7234c4a788288ea71d4c3ad87f2a653051c397932782ce4c963a793239096244c4a553218d561b7298fc6ad05d54c761fe81450e620d9c3a7931b912e25844a153198ef2159a98bd317058e0b147e853179f7a0b34800408d814e033a045c08d001a022a98ac6430ecb1d5c3b287f28dc3105c98a46878c2e0a141b6806504c51a0e34385b70d051b6e36d87e30dc14c5633580b308d5042e3c183be8213042c0848202a61b1adc25942e9880e0ba23e7c6b7096d1f363e687df0f9d21f6986887c918f253c4694815902a231a989c14f0405247e4a7887c91df054410148c9903e23ba40cc819123d224640f8890911b2064464487590ea2544446482388ba208c44153118d0a4c3e469930d929e248246dc95110e90b9620382e49047208c46d487f90ea254443f4873929e21ca440c88f106b25044404697926620d20aac15502ae00a2349c6970b8a1a4a0a6c14d029600a2209c40108254c2e3bc9309832a159a983c6dd0bee1b7a982c06904c54c0e44f896112a54c0616382c5056242ca97fc22905be0a9a97ec2cd056a483297dc1f303f2076a97cc191032a11b297bc1f503f6076a97ad2f52196122493e52f58916121c8634235843e08d2979c2290b9e0cc413252f19526134454752ef8fca1f7c0c983c0a5db4bac53e8987060228d2975d2eb14820bf44cd52eb85fe0c544c052e98fca4b9e030806504054b9617f8315167d4b8e97192e5005a00c483a52e5a5c63f5401b8fbaa5c700bc01a803b1f79) (ReplayFast.packedGroup 6 0x54663b887a2aa2f00ec1185515818608240db55138e2a1c8c9e255118cc21a32a87c7e10fda1b62a86c72f028e14920c3c19f0f0a159a05dc0bb030e06da1d5c1890ee20eaaa55c21d2955542e3a08372a5d31f8c97482eaaa130f6c14a946aaa0f0f6c1e98cdeaa0b468413a903caa07228448e550187da4e92a7fc3e1274924c618e870506b91f7636389310fb9511e1e99446a6e7029c1159372a9fb05143988366a9f70b341639096a9f3472416290faa9ef0b2c16191c88c9b250c0c483d30ee21932a7ac1590a6953ce397874aa9e305140a38cd0a9df4f0c23c848b2571044e08b8113040553b60ed93cb03220ab29c2c00f270953ae00694e9802e035aa73c4030326080aa72c58f0b6537660c983c296e72dcc26084c91bb12dce5c584bf16e5538e3ef877f0f064c1c2ef54e180ee5212a6fc6b701de12d2a58c1492961537605394db8cc20aaa326c89f0759192e32585c30c9953660a4873503de226c1b254d78082033aa5ac6b72969535617281ff06e5534e03b8166a9a303bc26654cf8cd20ab2a66c4cd0b65532e0f383aca9931dbc3d154c782ce5316425889aa987528c0da54c180860212a5fd3a9010952f6189830d18f9227644e895ea97713bc28d47d991be23d43ec849aa973501417554b78832105c2b254b581de0baaa59c19303b152c639a8364a95f4c349e493e2a8bb517447154ad8332080aa55c8110b6552a63ef87e30ad2529e0fd84b2a94b51140db54a390ae2292a23c1890ee2511c0db54a1908e209aa4fd4450f4152760c5854aa7c703bc9f1549b8016220aa33c21728cd51ee201947aa933010c9d48028a92f4ea404154958a5e187421c5493832a163c0ed5491833e0f02a47c0db104150e64029438a91b17ec324548b823a0592a34c18928d152260368166a90f063c0c88028a8d30f4ca345485828a059a3ecc7d90a49238648088e0a9071f843f387caa90320bc494547f8e761fcaa3ec4510d4a1262a3dc77f07821bee37d87f2a8f30854a3bc80f082551d601c80cca8e7017c04254718f060f0aa37c7790b1a1f2aa36c189079606daa35c18928d31dc41d65467901a16caa32c6610551518e16290aca8c3203c36f545f927a22caa2ec8f70a49516e17282eb0d620ab2a2cc8711189515e3b984510a99507e206941f02cd5156072849aa8a71e142b55451823e0592a27c1490a49513602380d086671dfc0cb8333078950ce33a87f70b02062c3b784510f4650cc2a6544b91fe213aa24c85110b9511e3d1944590b22572a21c18d0ee60eb2a20c18d0a9950fe02e8260a87b185c130543b8302022aa1cc2170b3616caa1bc1950ad150d63108438a86722bc4ad535da6ba1a12a18c19f0f0a15a2a17c11f036950b64268906a8570eb414982e8906f20dc45b54298bf21922a13c041284b02a406b54238ef215a2a10c69f0846126a49bc8b9126d507e42588b6a83b108c226541ba752021aa06c18b0ede5006268854aa7f31ab417453e38d6e0ba29e3c6150c914efe46488c0a7731dbc2a553b5927a24729d4c05900b6080a9d1c00b10c119162fb8644a73707bc48d5385802e020a9c0c6ab0dbd4de607382e4a6ef1ab4173536d908e059a9a2c04726894dae20393c6a6ab08a49f1534f8452503299ec5eb269d4cbe2f9933a92d74de49bb4969860650024b3c5a127f1259624593be9047027c411496384524ea24b0c3f92745255e10f93b892ab00f49da49518cb24e6a4a7c5a12701252601d932e9283087c9b5493380824cf2489c4172709244601e936c920b010404348bb8bd24d52191c225064508c610f8230853b088c14e42a184460a8214fc223053d0d9e1fe836684a30884128424d84420932127c221049d092e110824a846f087c11b4233843e08ca14dc223053508e610f8238864f0894193440d87f210322a6c5a10a9912662d2849890b722ec42d48b9917622e2453c8bb114d227645d889c909b22ec42641ef922607ba42bc91310ad239e48988e6915f244c4824837922620da425c913109521c64578870905f22bc4174895915e2252005c911001520b6488882c91e3244447840a192660282498c9331261239649988e491ef252447b48d19292234249ec95712a924064ab89009143255c450491792c2245a410c961104123fe4b088fe91eb258447a48df92c2237a44fc961113d225e4b08896925724ac49e490d92562432456c92b1159242e4a0890a91af250446b48ab928222aa444c941111120ae4a0882a910f25444434865929e2192409c94f102523a64a788e88fbb259c3ee495f92d61f7248ec9630fb9246e4b487dc923325943ee491792be1f722e0c9190b81245648b85c090cb24542e04863923a1702430c91b0b8107be43181ee90bf21840f7485b90ca07ba413c85f03dd208642d81ee8143209c050400b9042002a40ec81d0015206e40d800a902f205c00548139026002a9b2c21f0bd64d921d5c3fb07550eb61fd83ac8a9f16842a7454b8b42152a28fc5a30a3d148e2d185228a43168c29045258b46149224bc5a5092d126e2d2849aa7ff0a049ff53f788064fda9f3c27f27cd4f8611493e0a7d308ac9f451bf880646fa9f2c41927c94ef632c93bca71f105c9c753998e024e629bfc41726fd4d362f7934ca6a7017c9a9537187f64dc29c4c41727114c7e203931e8217)) (q (ReplayFast.packedGroup 6 0x3bb437a86eb0e5617f477c953f0d7a106c34046ebaa8a3abc2f487890f7a55a21efd5652a8a3abc01d83df1de254bc433886f10da222c41f892b0252049caa7955b1dfa1bac1a68ede8dd75614ab283df1de254bc433888b10da24acaa28eaf007621bc41f8129024e553caad8efd2aae3be4a9f886b124654b414c8df908060fdc20383cb07b219fc3ff833d1dba0c8c37786ed0dd6051477683670a1a226469386a112315616ab283df1de254bc433888b10da24acaa28eaf007621bc41f8129024e553caad8efd03460a642018405069a3b7c1e581ab064e392c76e86f72ad70cd4ab3c011003e0342aadc2990416556c387870d07b21fe476f840d116a0cdc44c8edd29fa0c92aabc3df1de217f43de954f2aca5514757803b07be3bc4a97886f107e04a40d188c310ce23a4289841f0b3e151c2d38ee9088a11c477a8ee50ebe15443958eed0dc61372aa7d5450bea3abaa97d52d2a8a3abc01d85f5047154b6aa28eaf08061004aa3952f1dbe3b6c15e82bb1df2392c6a1c7c30e43074c1fa43dfaa8a3abc01d8299043e0f7c77e85f31a861c844a44d4387be3bf4aad95451d5e17ccab2803b10de21b441f892b2ad50f7eaa28eaf00760a642fa83df10de08e4390c303046d0f7eaa28eaf0bea559401d883f118604a420f81af090e3b7c77c87bf1a850a66aa28eaf07be3bd42f495572a5a00ecab2823910de20fc46182991de2553c77e95850252559c3905585aa5a0a64abec5011de155ae094870f0f12350a14cc2991dfa553eabe95572a5a1414ab54299aa9e3b7c14c958183a6100c200957f8f820fd2abec2992a8a3abc1ef8ef50bd2555ca96803b047221bc41f956509e2049c0ae84491c3210fc02094731dc10a66725957d1db6553c76f95451d5e0f7c77a85e92aae54b401d823910d6248c437882d107e55942018407080232e466c82992afe3be4ac0848908f23bc477287c30cbe0fd434a81a30bfa04a4ac1c5051df95606aa28eaf07be3bd42f495572a5a00ec11c886f105a21ac491954f1dbe55f476d8403080233642038cb9053255fc77c88c3266a550477e81a30f7e0fd2abfc4030802122c342955d2a8155f6aa78edf2a8a3abc1ef8ef50bd2555ca96803b047221ac491886f105a100c20384012a920aa41538ef90c9e023c24580cd0d0a55760d1955caa9f1004a96811d03ee07f41e3954f03aa392c0d595571831553eabe8edd2aae553aabed57d067a3bf2abec3c72a8a3abc1ef8ef50bd2555ca96803b047221b4495886f107e047420184010e0a556c1ae95631dda4cc427e870f2af70f4c66c55799136212c0b2557790da24ac385557182f20e6aab4cef90d7a54fc33f5557aa8a555c75743dfaa8a3abc1ef9557aaae54beaa28eaf2a965524a9743dfaa8a3abc2fa83de9a87068c2018401035e0fd476f43dfaa8a3abca96803b080208e4437886d115a350c77e95690e4255c4ab983df1dbe0fcc60c5573aa8a3abc01d823910d6248cab98edf035e3bc43de8ef92aeb54fc34284830b4e3ba2ab9c7bf0f823be4778953f0afa1a12390c83f2aca5514757803b043e37e420183f7080a101c20081270252081c3908d911aae34bc6a4871d031205146c7957329f91c8641f95451d5e00ecab28129024e081c10f8df908060fdc202840708021c843938da11aba353469c94fd03120514ab9c89b03de038c070800aaad31e24ab49571aa5a350cab68efcaadf1bd4395556d89e217e43af872b0dea13ec77655699a863bf4aa28eaf2a5a00ec11c886f118620fcab281292ad2144cab5c40119d155a6a9695451d5e00ec77895678b02107aaadc6e92ab63b72ab2c10101fe3bb4ab18edc9a875514757952d007608e4436892b10de20fc433888b1a863b7407f86e9064a141438795451d5e00ec312870d024e1fd498e4d43aa8a3abca96803b047221b4495886f107e1894201840508020cdcaad95631dbe3bb499884fd12ae1c3c386879507a64c746a1556388061014ab0c1190e020cd2aafc65f0d1955763c483f4aab7100c20286e30dce0cd408c8eecaa5b54b47405559807e08e2aabc2b11db554b61a5952d06763b72a9fc6552a7e3b6aa96d52d1df23b7caa387eb0fca10041a98efd0f8e1e646795555924619faa96d52d1dbd554eaa28eaf047217ccaa8c3531df954b6aa3840308023364aa4952caa8f551475782d10572551aaa7c40308023364aa5952caa9b331417e8b28aa97100c203953aaa8b0d241a88339069e3b7c77e8edd1d02551472581ab0dd203fc2828911107220f444588c1064e25941cf95479df2552476d554586723b741a48edf06a2100c20384012a8e0a2caa295491db60acc1cf8cb719b20bf458c55498806101ca3255459dea3bf476f87eb0fe21f94aa2554780920d4477e83491dbe1fac3f887e5272e506477a95458db23be43e386bd0f320b2c68d45e38bc6550e35e8680aa83024c066553f8806101c3278653055e02cc772553d873e0c9a415c82b10d554ee05382a6a65700ec093932b046d54e629393daaa6f185421c55358dde041c26d553384721c34a98c92b10d954be77c82d31c9554b61cf8edaaa571ba438655298dea4f92a93c405080e017412e552587f61dc448b5523912e22c2a90d4590469547e115822905cd547626884510ade4acaa8dc8090c821b6237dc6ff0df5) (q (ReplayFast.packedGroup 6 0x100c20286f7066a00641a183451d723b347238ed32b763acc128883911d2136c26e851d0a8e392c75f809f1026015ca9b8eba84a304a40d795c51d9104162fa894106760414adf833b1282041472195631cce37d401f854d2b850416ab18299020a09447c9955b04d2381401f95c2aab70cf47d942518ed209427cbc6550d013df62a6823684a3094427d85052b423d5600f8e318022034a713c01701a538660208e189c1f107c99f868084a300fc2028401067a0944ad28e0f0736057419b8127107a21b471382389c1f099cad286e5807e08dc437883f02520b760d180d484a300fcab1831d0532100c1fb84051c1e16f437186e70dca0cd4700801101fa006419b8f411eaa099c14782371c62219c437805310e620fc128824f024e04a40a2836505ba05840d395969eab00fc14c840508020e6c0ae8127107a021c4368e3104d608da707c03f2ac60a6420284011c1e0e6c0ae833704d2100c20082372b8e21bc4368f41107e24ac095870f07a60f646494e0f807e558c133828f046e571c4368e311256111c2208f7d1eaa18547ae8f97265e0cdc7a04105807e558c14c8221080610147518e9b067a3aac27c86e7020a0cd407e83371d161da4aad8267051e08dc707886710de21b402988e91026230c49584dd083e4cbc2a384551d4e392c749555b9d361b9c27c803f05321014200839b0302383c135823710da24ac99784471d4e192c3688e96a9b34efc26d4105aac63a6c19e8eab0dce13e418e87690baa396c74285c70b9e37dc01f829904420fdc13482d9056208d4433886b123e21cc474888912a23a4c9bf86430c92151c35d828f09ba135caad83191c1e001c082821101e6536412555a581fa5692ae5c5d50b8e57263e18694ab8f08dc43388e90202570c37385a309b557163de875f0a261caaae1c099046d57061478405080206043b4839a9ebb17dc7ae454d84d20a6204cc6e709fa040414c822107ee219c437886d11d220fc49584db09ba4cc4093870d0e1e1cbc0a3876f0af2062c10387f50e9e4ca44a58053115e07bc40980990a994cee27e86e7267555ae1348236aab70b6418b4e5b8806101caad494186762504721894f929e1124707494f808210fc7318e8e928300fc14c860904da558c110894110ce21bc436883f118624acab58505266a1124222843f1cb6253c7188f55285b0104731c05f030202124a7c8e902021b9c998812710ca136c26e870f040e051c229876f0aee253ca1681669cb723a414c82211cce382c7318e5b02021b9c02f886509b6137428e8453086a127472f556baad656fe19e8e78aad700fc14c826d128221bc41f956b2a96558c20184051e1a3c6408084fb0dee04a419a81a32acd55ae01f829904da2504ab1956b067a3e6aab5c86f107e0a643048403080a040427d8129034655ac37186f70532088443388e910ca137432a86590a8e3edc7258f78ab7b127426655bb8806101c330955aab730b4c11a55b78a92117aadac2f3061234d2ad9ce4f2a8a397aad7d5af124d56c602e9552ab5f20b4aa355ad86021a02ad5c6f527ad56a60808126aacb1b743214e2785863d3214cc2992aca389aad3c75f0c85569608095a0ab47169c0ec55a188061014ab183350dee3e6aacfc0ff02023ad4ab18ec4ab3b197cacdc5f72b331b443485565880a101c14293ce9ebb1b443214edd9f6e13fc7d24eaf801a036271bc403080a101c1548eaf054d389e14c8edd1c4e3d74ab28e36ab2f2264413559598d20bf46374e37888238daac9c5cd0d19389e7138298ab2317f439585d50d19563e2e1958d8b9a1a42ac5c403080a043419a5589828e53ccac3d32302c9561618a83011a5d560e32f9388aafb073c09e55758bfa1ef439555738b9a1a52ab6c55109cd55a637a810f0a224f5a713cedd087e112471395658506549aaadc0a7055d555e00680d2aaa7010caa8c1770109551e04980caaa8b100c20394e98cd602cc157536391f6246a99cc83f02513bf632c845c9df3204c9b14ef58b9a11aa778c48f16bd3ba608086e709b53b962d280e503dd3b8624693389dbf23c44374edd880a101c76dc62100d20992757c5cd1d03005c1324e4b8cbe4dfa70cd4e901090a6670c8ef105323a04aa28eaf0fd6100c0fe8407007e3b84243848908ea3be47258ee50cbe011c054937f055e159c76d95631dba0ac4aa9886d115a03440d181cd1dbe0e7c1ee83530f363bf2770ce191de20a647408ee109fe5542770d5451d5e00fc2fa82991d02107c46288710472551c1a58ede9c330a6474085a71dd2111421e84471dea3b8470c81770086017c1478088aa5f073ca1244c390ce21bc43588c7105a248c22e80cb09861a02a96c1cf01ad3bb604a886f105a03321efc49d0dc10a661ef82992b051bae2a8937e85330f7cabe86eb07be13c4ab295451d5e00ec14c952d2a5e219c437888b107e048c776834d067a1d8c76f8edd07960f6419385b90dc655cc3954eed87be170c2fc8ef509f63bb42248e19087e3b84aa7c5272a7f017c21c4df9813e196422f46eb87be55f4aa28eaf069a3b7caa38405080205743b1839b04ce545c435892307be1bac77a956d0f121ef477c85ef2ae91bae0ae8763080a10041cd86eb08923862375d5451d5e0d3476f954704ce545c43589230ec60f7c278828f1dea17a428084fb1de2) (ReplayFast.packedGroup 6 0x101c200839f1c9e56cc1b0812909f614047338e6b0dea1d8caba8e75053a0f34614832118550d861cf95b31c9e03fc2028407080206bc1e983cb1cd60a7473a87bd1a9a34e4190c32105350a7623b86530d090a6e14c82210806101c123824510c6204c327808f055d069e15c82d11c9e552473a40a18246041405040e185320e7c32a81a6814300fc2fa835d1efa21ac49180a11d120a6c070829d09f614047948f2b0dea1d8c1b0872b0f121ef479886551f250d862fc8f2d088a220a14ec299080e0b6465f40e1807e17d47be886f11863c0407095452b76107c79184771e610a6e15c954b1e01028601f85f51efa21ac49188671116247c38280a106c20a6c15c954b1d090a6e14d8e852a8a56ec72d8e931d4e193c2e285d508ee1a14aa187891d461d84395429b873e217c14e829b0b7e223e004832690bf0b6414c454b89023a7a22bc65f0d290d8601f85f51efa219c445891f053203fc07082b9073e0c9c2df81a785b20a72070c50109f600fc2fa8f7d10d6248c070954b034d06a622285a71f0d069e28084fb0bea3c3478786f50ec6069c39587890f7a3c5c7c9864f0ca61bac78341a78bf23c4c22285a71e110386168954b1e2e3c3478785fd0dea1ef43b1872a814317d401f82991152223cab580ff053208841fb8405080e1004433886f107e230c094841f0352069c0d7854b0796352469783610642091c12288651026193c22b80e11cb602846fd885e8a97222c14c822108060fdc2028407080235146938d57064e0d841b1824504860f6437786ed102632546b380e1071e35943fe874b129622bc0f7854b1c0616346b1488f8532100c203888e91530a6420184072a963a14447c39f111d220e2d38f248e431da4321470991722532091c1051c8e4cf475a81231cfa1c241a98ed7110617c475c8721020e3b1475c839f0a160a642018407111f0b646934721873e1ba41938893111e222c478883512721c82441c04709e213e427f8ec51d92043c0bc957c8e431c3c3c487990f363b4c76481cf2b3e4ef475f8e4b0a8e154426e8ec482473ae475a81f703fa047407f803d06ba305c0d181d90e4205741c88123107220ec44588a911061434aa58ec51d661bbca9e48a991561e243de8ed32a963acc1cf82bf07b9220e70a88831da60afc38447218ec6144c390954b1d660afc76987bd1c291c8628987210f12220eaad8e151da617b401e80ff053208841cf865511521cac2e185c50bf23b3430493390dde3b143758ebf08ee027c9de882311061234005804f00ae10dc75d5339864e225443148a9807a03fc4544e15807a03fcadd85fd1d661cac1cf88a98dc61bd41938ec5112613ec99c47218a2603fc3908ed32b7617f43de8eb30e560e7c37183dd064e222c454472181fe54dc390864f0caa3852a9bc4830b4e3b02390c5ed0a261c8427d95371d89305e75c95970a02305c76455378a8a169c29395371d81305e14c8403080a101caa58eb3073e56846648c17196e047c1218bad071a31b2ad0c2bf2b3e1ef476955979d72100c200954b1d660e7cacb959f0e4e30cc1ea8d56ab3f100c200959f18760f5c617559f880610041ea83db1ab9565e201840119ba305c66c872719c70f64671533d820a4cf475a558b890e4eea99ece472b160d2c1a68e7d1dae03fc01e86e9267a24fc41f81290346567a99ec5f1007a100c200870f0f120fd40d181d302523b2441e933d11823b4c20f848108ea1a4c7608ebf0da202a432f8ecd08d610fcacb559f81aa391aacbc49d1d75562e1a5834d1cfa141476b5563839e0352aadceb31cb64e862e285d50e553e4e20d86849c2b396c7594941888e3852128c24d0b7a0c92082c1050672094419e8ed68e4300f42018401083e231445f8841124604a434281af07b20f4c76485131aad094608283391c8e0944384d54b1d6519b6461933484a30414ab183391d8a1b9c1288e4709f21c24ac58e7d0806101419a801101fa007c01e8027045a19b43908ed31c96151c26e88f310822502390c1052ac60ce476286e704a2391c27c87092b1639f42018405066a004407e801f1f261c3c3c4840126764cf4390466d9d8a13e43738f930e1a1d1c149829904421fac3f88ebf0cb2556c46085c127424cd430286090cda11c47668f5d1d81556e01e883d128154de21e8ebaa7430a6411088c10b824cd4302860908ee177c76685f71da53e4e01e84f9127e20fc4a0c12910c3068c06b4709aac63b1427c86e70baa171c72d8eb30e123b4c4a08f930e1e24e447484dd0a8e4dfc75f809f0cb215244308ec90d2a1f0c1598eb89f2717542e387890d292506acf833b1cf9218648f8e5b1d66218414c47098baa396c75995631d8a13e437382990caa1c24004959f1cfa0d0475c8799057e1c3c49c891f10c30b6414f47098baa396c75986550b8e173cab18ec509f21b9c4308e7d06823ae43cc82bf0e1e1c2449d88f1124613744a093a090c31754ab18ec509f21b9c7c9893f0e1e1e244304f938dce3e4a430c40308021e643cb87219d721c84764470985320884493893f10c219fc38486090d761d1c3218ecc9f2713ec47888c309ba4cd44a0c54708ee4dfc75f434390e6093a128c5f1020a558c201840506861bdc19a8345068e03f476282511cf90d0e19c8ed684a313ec01e85e70bda17842dc82990442)))) (q (q (ReplayFast.packedGroup 6 0x169c8de4d458ca611fc22e8ee10d01350e04a847f0195349e0bf81710405348640287c688bb0254329845c982f169c8ce494f888646ba478c36904c5236e221908e817702ec11a481791b6205a455c071024d117623f845c8c1b049c38684db02ba1832454c841024d183628e87470a8916e639287c68a9b02c405983c28a971d0ca7a43618b8a170c24e8437063f005c2354319812a194c23f931108b90a6e0838327063e08e2128c24f0632222443b41a7a77e107a0afc269046902ee46d8868814315449f240978246041405084f1007e17d404b835d0176394c7218e57034e03fc11c886710de21ac438888b107e248c09481af06c239ac193850d0dde399a05dc15f0bea00fc27882511d163df407f886710de23a441f88c30252107c27885090a263d0405d8f4284a300fc2fa84f11efa21bc461841f107e219c48f887102be0944aa58e8505720e7c9de8e930fd607f428485130ace392c2dc42518e4e222c2788407080203fc09481af0a2614247c786ef064e0c941cf83d307963c3c14d8d3882bf17d401f8e891e3a3df4437883f02be06bc12843f7864e24441e9870e84a3144c795415f89e204a408085091e5102ee2bb80e0812f048c05084f1020a025c7298e431a42153204bc1230bea00fc05084f1020a0a6404b834d0176057c1288f2b11e23cb4ae08e1d04d608dc43788c3083e120423a8f252b3a3c8a128c34d2a960f1c2fa803f0532101c20080ff1a423c6413482b105b208dc1288cb918d221bc1b1838d071e20fc5d48cc50252081c3fe81a9881a1c243a5415f880610046a140bbaa9617d401f8e891d0a3aac374894f1d4602ec1588238817721bc43688c31256107c387854b0f121a4c74986d108e23a5a04bd54b0bea00fc278829904420fdc1a680971d1237dc7428ea71d560af432a86e90472253c433886d10ca24ac306860b0e1e1c343c587930137245c04cc9430e9d025e1a6954b078e17d401f84f1053208841fb809901fe06a478c8e091f6e0af411c886710de20fc4618129024e107c0d1815d040e121c455805302be204c04b809b289202ea0d4d54b078e17d401f82990dd2305c78b8d27047221bc43688a9107e230c4958911083e1c3c0d485811f49349eaa582b11e2d305e1e385f5007e0a6460b82c70471305e37480ff0442219c437886d111620fc461892b1222107c387867310ca18244548c16813317d401f84f1053208846fe8f011e623ccc47882bd129202644378f291186107c24385071e5516e674f84871d4d0c7e445886684a3094443382370b7216d4192887504990946439888b04a102860508123020a0c7c7218d270a9a04147298d2181fe17d401f8d21053134a623b8e749a4f14142a6c34d1cf10c7e2018401063e153474485010a0a3cac6938f328a9b0c7c2a685011c05153618f8d291a8a35942828d630a0a13ec07f8d290bea00fc14c82210fe208042a6823710ce0d347d98f9b2b8238fc0298813013e3de42a886eb271e17542d384e70a4e12d26b2c2991d3e5604755826909f23a6c2fa803f053208dc70a88670b76181430788c71d1e149c2198439091a006427485470aa23a4c04f84609a8b0a6413686091a8a380c74f8d651c2b17d401f829904421ba427c82371d36219c432864f0cb21bac7494e0389fe35961a68eaa9a8b14042828d4503a6358e1a68faa9a8b0a6413685f5007e08dc4358923080610041fa87891ac61f043df8d451f49358e200840307ea1e247d587c31f6e351615e86550d7a19fa694d54b0806100474285010a0a3c3c78c8d2783a655fa18fd54b063e3a14aa58f0101fe17d401f8299069a3c64690c6e92ad6100c200886f10da20fc49581292aba1c3a60bc6e9064a0c9c387870d06c651ac3c9874f128e228a18fc31f05320d344788f2d182e38741358e891e6637f42fa803f080e110478f82d919120e3c1c695c30a8a149c7944c178532101c13482d9051e3222478c449087e3874a168f1e9157386471f48a98dd203fc433886f10da222c41f88c312560c941938911024e107c387870d06c60e9410385810fea06dc3a78883928e214a18fc2b111060a64201840719ba32fc18f82971151152e32f85f726ea1a5436887c30a963a5a454c5f5007e088412182451df1220e2018405080e35146908295199d217e20f88c510e208e2070c10701c10c862fa955881c31bbc26e40a1824604140508e57007e17d47be886f11860c847a480e12776120c2438f3d0b4e3d0a070c0e12a963c0a070ce8b0a0a3d3427d8f410dea0c847a4803f0bea3df4435892310ce247c14c8221057a19547c987890ec61cac2e280e11e721d8616c895086473b9448d43219d1600fc2fa8f1d01fe3df443383211c4656ec7818873123e0a6411095c11e8e09b430482b105b225441278f3900ae02a432f8f3508d612742228f3c864356ec78182990442014c409808f013e3ce432f846b0882111c79a849d1e79038627d85011e821bac7a140a1824604140fb81fd0142394c72181d5007e17d407f81a70472219c437886d10d621c4445883f115a248c1ae8321064e1b8c0708e750ec617f4aba872b1cd61e240d783dc81c3222c07f83270dc616fc191891f05320884201840701c2393cad98477053a1a043c487630e5617142fc82af1cde023c3158813048a34a2190c0ff080a) (ReplayFast.packedGroup 6 0xcf41e053e78fd21f8c2dc93e6ac1357a4800454d8fd2127c2a6846aa7cf42948d087e90fc631fcb04962f18da0f0419e90a524cf189430151e999ee0c145b351dda4ce31ea852c4450fd21f8c30087c723d21af48ee82cb2c6233dc68d8fab04e21e64b12848b2c1642928eed1e90d7a1fa43f186010f8e477416682b724ce09c413d93e7201242748e780452c57029c06953e7ac024f9c8095267994e19ec65951dd8d7a171467b8c7b04e209ec93391dd08ee122c8ed961d2139499e67b85c508ee122c933962b1f86586cb1bc43f217d58ae9f3961d20654f9e3f487e327cd587624f9388a4cf17142e190352186499ca1f86b7271147a63f487e30c021f1c2e291e92c3a0b241599633060e09c413d83392c5658dc851957d23a158de15987e90fc658049f3901eac671f8cb1996372c730ce4b1556378fd2585cb1ac1932c2558ceb198cb307a2325ab19c30b2c2e504465183d1192547a63f487e30c021f1c2e2961d2c6209c4b198cf71f565894b0590a308f20ce4ae691e8ac671fa43f186010f8e587431796318fd21f8c63f962f18da584cb04cc7f2c5e31b40f8819308265822b17c3cd07a631bca088c02ac3b49c4224843f2c3a40f2b16c05f086d5846383838f1a3123c6b0888f10e361f1ab15c7e90fc60f040f88193082658a41818d9f07b6310ab14ccb307ae3282b13c6e901fe0c9ab12c5c5067257f2b11c7e90fc63eac68d8387067a33bc1e083d903263092b10c7e31f560cf4afe561fac3e0b2c1649098ac3f423416691a0ac3b498cb0dc4a326a558062e285c32c01586665983db181d585e1868b1307b62b92b0acca307b63022b09c339078123c62e285c320020174a1f88f105c257f48c89189073e337c3168ce0ac2317142e187e320020174a1f88f105c257f48c891891f5657ac1cf831119b1583e09480090199583607f956aac171fa40248339077e0f040538193019d582663f8c0307b231bab03c30f19dd4f9e9aa837927cd581648b960392861d2a7d5cd1b19be3eac1e6941119dd57363f4854d077e0f04155819f0d6e5732b00c2e104c257fe00b82aaabfb1fa41df83c105c257ee05782aaabf30da49aa55f785c20aa2af5d4111f560c4ca98cae716320f4c595552783e20f027d5cc252a0e346a261c2251f550a6e377829a88e711cc26154e38fd2538a7bec4f71ef953ee01e95309d7f11dc75f54f9a9f653e2a70c20d29c14d56a93935493e727ccaf555c78c22571a42fc5f510bd56e601b95b8abcf00ec11b4f3980723ce2753c4031d4d3a2e10f8e8a9e4b00e4792429d8bda0a72974c0eb25d151f6072947ca8af0634a2b5421897e5082a06c5732819578616095e6ab4b0a1caf0535980624d621d5c3d3075554e62859538a9cb085ca725493842e524a4a8c22312a1252610f8948aa530114ad245118a2254a2afac38707e957ce16182b1241557c6303860923c157be16182b1240d27ce17c82f313e557b617b89f2abd725d4177897aabd3010406955e78126579632a829eabc7154423655e18bf21d7c9fa55df8c22184c3f955dd8e620d92aedc58f28cd576605380a305d1575e00f801103960342aeac7ed0fd21c0c9f955d38ba2172432155d180ce10d2ae7c1f903e6075aae6c66308dd571e32d85f70bbd5716147808aab87186421b55c180c6080a824c4ff0a0a458a821d049208556fe144808aa093111c82455bb887e11148d355b7ab6e10fc21e92ceab6f4a9c2229294a09311242209290a087412482d843f20854126222843d209156ce1a781d8ab4b0a349cb55a1841e05924dec229082a188411f49bb937626f42ef4acd841608441078accab3f242c476559d8d5e177aacbc5b303e207d42b487e90965560637b872aaaff02c42ab846c90bf00fc42f557d814e0ab2ab9c7e30fd21f12a15c18303f650aaa36c20b28d955ae3748324a65b00ec9968236aabb23d44a14e8f84fe021a742c5491d0a3a3aaadc2890111556610f8949273e2542aa1c1cd289954f61f980d4aa6f0104046553189f63ce2a90c18101113df60d7879b1ef953d6a988236a8d70a0c9f054498baa171c34a476184460acc3b05435814e0aaa72dc4f308ea396aa07c13901a94e7608386ef2671094616c82508e1b1b9c3864f9b859e3e6a9ccc0370bd20b1413b8234a6b317a49ac53758e62245a9b0c66105594cf6421816692bf21344af5311908623d42924fab9f26041c7a64f9b8bd200dc11c4f938a9203827c7c5fd0f7e391a7c3c749128e24627bec6e71e3e4cc27a6c8c910393d0e374870e9e8311dc32988ed1192235c460845f00024eea23dc65308f6152422c481f903e230279ec5c32ae53ce623c841e915322a44624f35816619ac2374f2b928e1d3a794c03f2a42107a792c489083d3c8e0938f1fa81e1c3a78ec3f30f913c3e780851a9e1b0b641274f0188324e6277cc65f08cd3b9602f84349dc3149476bc4430e9d3b263c2819f07853b161ec83d317853afe3298e0f8bda383a75dc06928693ad61f491be9d4f200c9b04e9f81fe1ba40938e9ba73a0c9a74bc057049d3a4e3b486489d1f025423e95b69d170b4c4a44e858b7e1372261c0950ca6130a73ec2cf047139ae3e18e469ccf1de42b14e5b8a9236ba723c6610d29390e33086909c3b1cfc2ef4e158cbe11aa701c66b08d935962d3905e9ac7)) (q (ReplayFast.packedGroup 6 0x31bc17d8cb8abef247c4a849378d8e24dc20655eb96420c5467455078c6231ea95cc5970f8947ee678831118f9471e67891b3862a2ca28b8d0ed01ea41727d5c3490431358e6b1830105fe2c6a6b1ccb9062a2c52496c1d301a91f7608984ee8cdb15d42a6c451257108662a687dd0fd21f8c33685f90c02467c1658219125a33bc209941103e230946b1960b2a0d24b630085f9233e24b46b1c7251a3524b63f487e30f120f647d596251849086633682191ac624b26bfc82d1a8524b630085f9233e0b2c392892d212d358e33682190bf2180436091b9233e0b2c2e2961d236611dc3928cfa982f0c4c573421984320e1c30085f9233e19d4165881ba3f62c7210cc6010bf2467c33a878905961f8c8b88413282208640f880d5212e206c0458ffe9037467c3f480f515f654c413783c32c0245da336c7e90fc61f1c336881b0596305c6bf8d1b0f3a1e648e391cb051e400c2238d629aff4e943f487e30f8e19b440d82cb1afe1e64ae6ccf32a4f0c54595526b8e621d3a8bdc477090e46c26bfc6bf0d82305c165869923960a3c31f90031afe33cc68e82ff0882331c3a886b71296341c473849708ee33ea6bfc6c10f3a358c8e34c1785961f8c60b8d1b18f61e646bf8cef082608645dc8b2700ea022c8014d7f98f60c3c5934c1785961fa43f18cc90f32305c2099411043207c406a808b2136400c07a8afb2a6209bc1e1960122f5305e165926b1991206e33687e90fc61f1c8cf91a31036587c60b828f070e3fd46bf95271b3e0c245c655278f2e467422385a72331305e3f18c1723bb504406a4c17982e477465983031b3d477660b867b1af60c0c8ee543f80be4f4a9f3c309060a328260bc30d0cee0c1c589481b90360a3c7fa8033182e346cb08844708823afc8cc919506c2465a60bc6c123323fd42e18c170882465425184330a4e466c27c85371a1d305e36091990f2e305a8fdc31519c9206e40d8cc91a35206e8fd85c5103633da8fdc67523f549ae33a91709b13362458d831115f547ee8b8838b0c9545c6672831118e13626189831518dd19b63f487e30f8e08f43364d7f861619dc33c8d7e925b122c67d466d8bf617141a7892d059a0b2c15b90c9250644d4905957d06720e7491695cd0dd203fc935832708ee19b2496c34f0bf617143f487e3274a24b46c496310622346c7d583d92c6a3092768c193078136269419135007a14146c48c7b1d7e0bdc9358cc30d6e4e24864848b19ed36261888c7f0cea31c26a6d1fb04de41c2664cc7f06262caa496ccef19e619d467247dd8a9a1f742fc860123911f762a68cc90fd21f8c3e39171047a473449683870fba0c2418583d717191f762e28cc905664624b0f80a705561adc3ee8d9f07b61e6c62193e723891f7666482b323121714b0f91c9051e18fc1bb80a705561adc34c87dd1b1236846a684bf18571fec9bc47dd814e0aac35b90011daa3b4434c83db0f2a1e3c3cd91c527ce30ac3ee8c44a7cf073c3709113236a16642c785051b1635d42288d80a6eb1cc404d492d8a9a33248b8823d23920a3c80091cd0fd21f8c3e3892d1a361e6c22391c50b4e46ea496c54d19921a643f487e30f8e45c411e8ed11daa47348e4863f051e40041c3892d062a472431f937519914de639886c70e9e251c49747dd888e1cc43ee537596562ca43cd83d90e0e471457385991641499e22091aea3d32cac1e68b18925b33bc6798cf10f2a1e3c22386c706ee24b49ba8ccaa2e31fa43f187c70a9a33248b882b323d24624b00917924ce4f9cb14830326f14f9e15991892c3e029ca0894d7200209bcb0c537992d23282933c7e306160c34183961728222c0a8f4c2b3059217142fd963321f6489418396392af945c62a68cc922e247248c8c7690c9545c63f487e30f8e45c468d8fab06720f040f88193082630941ec8ceea2e358c43f487e306220c4c19c8b1b0826549caf5466d8cda224a664d2810bf64682478c2fd198520d61868b028ec331ec3158c7c8e5331bc63f83cd18d9153631285c50a9a1ca441a82cb056e23c4b0f876122f923c611e854c906b1af42e28cf7047a499c40d87252c45206e2458477090642348cb961d23311ca62a686250b8a1ca48b886012342587c15991890ec3029c15582e12bd20a42394c54d22e208f438291a10c4a171c2e287e9071e0ddc1c6838706a61ca4392833d2226588c8c8803d0d8a1b0c8dd87612bfa57341df83c122f20a448da80af033e064c0cb961b2bd213b42cf91af213247048e2910f00ae130e04a84c28ec303fc112803d0b8a33248bc829111e2586c8da91af00ae1d8484c847919f6336c1e68ce48ec357a4abe808f2312206c41a876099930904afb9189073e33845d68cc922e753f439888972c0545c62a6823d24cd429600b8084994f4b0423c90fe91e317142e1849f27921ae49bc846a8a9b429447886bd194e09c413d91e90a9a0b2c15b916f2c0245f22a6c5c527ce50fc24185c50e4a1f8cb108fab22e611dc2a69170a87f1fa43f187c71a363eac3cc917b200657e4afe53e78b8a170c8b78ff5287e1adc2458477211a4e248cb4ca78b8a31ec653961f05960adc8be8477090655f48cb854d233123c685293e723421fa43f1827104f645e4b009189056623c29f3d0a523424f9cb0f82b32312029caf4962f88924002b12c1932c17) (q (ReplayFast.packedGroup 6 0x1dc4664541183ce06d285dcd890fc639ce1f6941086c7592cb2682fb0d6e362434c838907160dd41f083ef066e0d8c63d8cad181e32cc6588c91192e0ac42d287f528d20ff4398950286c70bec35b8699182e593c16382b126020b1418696031cee39ccb0090bb16262c0457f87fb21460d8ca3495038ee2540ab27cafb18e633246368b9f18fa31ac10485a501be1fdc1fd81890ee258c2b26d64b07da3622b25d3a51b11592616182c7058a432ab23c4cd295547766c48b731b121f8c8ee56078a0a217a60bd607060e305ab03cae5061a300a17dcb3d05f631ec59382f91985362641a8d8918f6581c5935645886e03ac17256439fde01a435b95c2ac830c2c1868b52ac5f0c2c1868b5aa36b01048da80412c560b92b12c7fd283d580e588830d19614d069a0830b061a0bd45984e9fac5e472210cce9f2c8105060a09625043157fe5fb842317dd507e107941eab6b02a406954bf97160c246ce494f8d8601044a786c30fe224ce0208933297d522602d8534a83b4f9c21f94f8a7cf423c9aac2cd235d2cf659e830d05ea0c1c57e4835a7ce25a41858834a36b039c069517ba3760b348494c8b99160c2c17a8307190534d60cf83c4994345ec8da84752389322e69a8ca105e2322a7f7c06904c13eae7f782711ffd21d6032941c84333eac9aa821882833eac0a08875043110ee35b9603087521d643a87690c965914b21838726814c96398932529c121d6b2288750b8656d414890a529120a442e285c326820df48de95ff04c956d6b2295b510e944261c5838922122e2a8ded1bd119e0adc8c3844322fd591643a830d05ea17142e196430d72128c93386791665590ea448874ac83462415a9098ac2f039cb0b4b7387da035243acb732c8221d2b1fd435237b40048d3c2b71fe121d65b9838710e93a7e16682b7211521d65b9840f10ea2cf435b91a7237a3a7a884d10915bd46f618284c11959469e2e18ffb237246f422196010876469a188c7fd041e0c428ded1bb056e460a5b9c87526824f9cb1f85f916e546368858e9f96e212ec5b34b73a7ce4d04b1f82850ed2189435b83c706960cdc1bb838d1d3e588c35f8b7322162d645a28adf0ffa1cc4795c20f2c413a7e9f393412c7e189435b83c7040a085c2d5957307ea0e7474f8b7322162d645a28b8d0ffa1cc47958960a2170c242608d869d3f3fec8de91bb221646348db80330a0a3a7c3cb8077171958fe35b829104aa0b84ae188cf056e461c8c1844b1fe121d6b1f88752c831da41c3864aac7f21d418382f5061a0c2c5818b31050a1adc5a884bf23760b3435f90932c46580e9e9800d2c054ae63f487e3257135460a381451aa158e6826843f20e156d626686b7167b56d458782ef167956d617983051915548e033852f08714d06ada8b5905e22cf221dd341087534d618182ef1a694f9e9f38969161d4e5633c80c708a2438a21dc6b70fe210ec9ca80172a4558a6b1c9628a6831adc3f8852f2b86005c0759340ac7b41248b556398d8a1b048b45629a2b21af48ab536d899a410a0a0c141043258a49b68387078e33bc1c78d1900da58e4b1dc181177158e63fe820f081a22d44238167028a58d61bb8cd2ac670f841f783ed06ea337c68d8c2519a60fec0c487710fea58c63988145273558a60a08fab2c520e1c8c883870716346463d8b270c6201e47ff562982823eac10c83c719de4db41c78377071a34646698bb90ffa1cc4107840d116a22644a394fd04820a44312874ea21301ec3188ffe85f7442417d8313162958961479190a4cf499c80056238fe21adc9e9801701d6548e0339341a8b64d04172487f90fe093aa44c6b7099950761b68262a2132bec1808c68a20b01dc03d8afa90eb44143608874a20b472436291baa14b128c709c069086d30ae052894f8382035a49bc5370865233e8e4894f200121d635e91b88d87003c85246bf9ff611048d343258846507429288f5119d0c46a7e9523081905862d387c482871b0c63941419f5608641a68141070e0e2c3258602828308647d5935526da099c147828506ee0e34afe8699078e0d341a5833706224d543b489370d7e1b040b09115220a3f5488086e9064a0bfc107840d116a211cad0814102850c96885869919e2332c2208731028a44243a784a31296339c42588e70936078c0b241618d320f1c1a6834b066e0c449aa8769126e1afc360816120063fcc7f780ff0dd230ac17f820f081a22d44238167028705140a1832510ea092a615cffb2006384c70b869919e2332c398874f0b4e250cab98ffd122e1e3467941618d7e0f1c9aa8769062205846158315081a22d44a391c70e9e1cc458b4c2b80ee2c6a49bd1132002111cafe816118561ffc49b4c2b99e230ac665536d84323eac8c89355869a180a8fdc3b105591b0e2118c768623170c188862b0d7a1b0c8fd8cf106ee0e3417f8cd5177633140a2820f081a22d442394890d6e1894148900104aa570c4a743118d7a1b0c3f487e3071e0dec1c895f906221adcb11900126da4d54637827122f1588e22191af0a7210cab10c40d1e573cac45a561b8a822ee2b0ccad106262e7a188cb9f06222eba9b6c20f081a22d4668936cac2f029c172560b8a6e2c8ab01c1f5039202341724cd1828e051429c8cd0abfb2ebc18a8ad0a97b52f459455f9abf20bfc1888c68abf3) (ReplayFast.packedGroup 6 0x57f4b2c965503c633aa472c84d0d6e02ec2fb8693099a50e406a88e5061a58bc5a88b4f15da18ac25f80c721d5239606a965b19ca2c6c8e38c190c56030c875484da682358a0f1c14508461cd429288f911fa2394426942103c6059a907d5bb056210fc907536da6da3622b24c1472c91416e1948eb49ff7416c13d82771ff559960a295dcacc70c74aee56618ad2158c0cc93d6a0b746e413a905aacbf1fa43f183c707aa1f242cd8af4acaf2d141848d4aa6db57e405d85ff0bee0a4412a86b72b864db2338cb591a9619c45eb564988461cbc2925623927a2512b08c14502c94de63fd9378ac0316342b441eb83d6126a78ec59b1e391136315844ca9932584a2f94c8abf34d046b188f1964e23c467755f7ac02322cafc8cef05ee330aaf8cffb089246e2a50c03f083d4176b2b905ca73f04240ad537b8af61e92948c18923df52840b251ed822a080a8f0c731028a4c9a05dc5cb017545c6307842ca1470b644a8436388ee4eea126c19f032e13b2125c16702834c8c3a540bb82820d8c12585c5049a1adc05d93012682594cb2440bb81762c9c35b8cc305fa1ae61c38cee8ce35384a6294fc849b0504125822f049a0b1c16285c30ce213348764671888e4c5cb16843d21b10936266814106c6092c05d824d0bf2340c2e285c30d720a3c0a08363049602ec59384c104ce17848b8803f046a21bc43588c31246428c07a905f26f64eecb088682849b133412644979f7e42a422190b0849b05041b1824b0ce202ec5938d03098217142e186b905ae099c2f091ed2c5a0a0c8f795b910ce247c439849703022c9c26095f10d322ee421f84c101be4784126849aa3df434421f90eaa3db0b5c1b18267028208bc2f0829105c2428cadc80f510ce406448f95e0a1470e1cb2f467181762c9c68184c1099a19c2126c24d11c6211ca7046718b864b348b8962d0ce142862d393c281770e1c05d48d18882436224bc5c50b861ae4b1682d72522578490e82e11d2e47b2226c7fb263902ee24b80bb26024d0417086b706160c345a882f5058a0b1c13385e10b8658b4851887310ce093e01f82368177358c35b849704ce17842e1962d089a234414380bb0916206a05dcd630d6e596cb2c82d723de109c21290a10176093a850c4cd214147be6b186b72cb6133486848d1889a1af42e184971ac61adcb16965b2cb20b5c13385e123de2344adc886710e613348f696232521234635e8d630d6e596c46851ef8d7a358c35b965b05ae099c170939e91a31334875444d892e358c35b965b00da099c2f086992bee189431f8287238e1fec363892f11a2113405d8d630d6e596cb2c82d72c4613348f750a3a146588c86c43438686219ab2ec019010957de2e184971ac61adcb16965b099a57dab11c427084a093aafbd2cd0ce310fc9494497845e125c1639301058a4d04b24931705c20a44223844121da43642d79622892f358c35b82d704ce17142f0965b007e08d4433891f092e133440d8671270e1b84235808f01ce0a7cafb82e4926b0c5458e4497acba18fc8e387fb0c4a358c35b965b2cb21a64363893511ce1334876905d22e22c7423c8441092d59766b186b72cb60b5c133822f0bc20a44170965d0d7a4e7e26690eb243a56e49cf95e0acbb1adc117829104aa570c266905d259a110c949565999ce0c5458f5555a1f63f4422190d884975554125522188ea4882afbc6b705c20954ae19658aaab1f8c9f8ce7301a94de63159378a31b41bc22092a4929f5554435443babee219a125c14106c6092c4a7843b2cba4d0221dc2b1058e0b0c11793410d6e13349a086b7231a10ea4a7c24b26821adc0a082b1058e0b0c1b1822f06160c345a884bf2cc21adc2e487f10506253c03f817b02da4fc410184cd05c6487ab30c6b716a212fc266843b8b864174938921f05c20a4421d965788824a4a125c3632cae092c6778b2705fa330cb2ec1810506253a125d65706c6092c0a053f1808202949f894d6817700fc05d4e978c1e3a5a125cd630d6e1334125494f80820214361805900b6535ca2d821729cd092e0c08283051e358c35b965b05ae0104133822f0bc21fc43f4894f010a1b0c027805900b6535ca2d934503260f04b14803b046a219c439965d06be0e0c12591c70c5647b2b2ec38f067a5972b2bc3632cae33bc59382fd19862c9c05b965f8d6e340c677965f071a2ee2b2fc4c101be084403b80fb1066211ca709634acaf0d8c0a09657071a08bc1c782910bf20ddcb2ed1c72bfa18ac3fd96550e6205143a7894b128625344258897117253841b28b1b063a083cad0840d023a0f1c1ae5657871e471c1209656acb7132425f8b1eacb3483c2209018acaf18ac3fd8377071a57f498e965599960c5458b565387c20aa2443c88710d208d2b28c20b07b22582b26c9011165580664595f918f5551e01b9547105608d2a81c4230c564a9299bc18b294a53220f0d33708bd06ee93e85a724e106e60dc81e1037547763b78918a17714e463b46038e3e1da430145b98fd21f8c2dc4363828247741b1826921760b1c98082c52c02428a85dd503164e0bec35b8d0301be16946c4869921763094104838907162ee468c96332749540e1b182fb0d6e36241838313163e1694134869919930e241c583752c3252f458b87fb07fa1cc4a7e8899274a24641f083ef1632))))) (q (q (q (ReplayFast.packedGroup 6 0x1db613b82692019091e3b682472671233e29b8cea8c0309ec137827522ed0586300816101761ab49808c05119e0bc41c78b3e919f18049808c0519060e3c5ad460182c24c0405d8c050c7a1ab447288cf05e218045a048cf91ca4c0405d8c050c7a320c5ae86018d161b6c30080bb180a18f436d84b902c21aac35685c50b86233c16390a5241e58b436195e92839483eb1f9316a14b02ec31e86db0d5a17142e1806d052242948de943529f2110c9f348e582c202ec3568c832602580c35587f511ca083c17883d7166a2ccc206867b116a22cc47b893d1673592444e8b390a6e2cda472cc0519064c0405d81610d562d445a7867b0976239411e88cf817630140b086ad0b8a233c90786c3055657a410c520fa62e4004a1a8e138562407a472c0bb180a18f46419301169e1aac5a884bb02c21ab42e285c30bfe1b2c709962d0d86239415582b1241e4872709d0431c260a429bdcb4f243f106c5a948cf80da02ec31e86db0d5a17142e18291214a233c15882c5243e50d4aaa489d8fea1c1c9bd41b9818e0f6c08f81b882c34c0444e8b2b01761a2c602863d0db61fa43f1872502c118063f487e30c01227698080bb0d562c7c2d286ad1906580c58d820f180a18f434c823d071e2ca4b36889d00da45ce32b960a913b1fe41fc829122e60ddc1208b170e620c44a7e878f113959b69809595963a106c590517385220ddc1209173162d4c0605d8c0519061ab4aca830905e62efc1c7966d1a6d08669808218acdb1ab469580c50d5634b425e80df041a591e03b80fb106623dcb248d31083614dc69755958176301464186ad1ff65084b2382fd2b2a1aac3568cbd041a01dc32b8cc10a6e59ae20d8cbeacd3211c1e388b50819591e6028c8301761ab47fd959528421aacb23966799ce083429b918aac8f320cb1dc41b19d1586639192b8ac072b44addcad305e22b5aacac0bb0d5a565417e838f19e156561c78cc4a88b1654a1b542199ca0bf465d531199ce0bf465e518b99d6428603b8656998f331c17e8cf29ff72ea417e8bae8c0318040b04c8fab0e1d2a3d2c7312a4906e633d8581037251143d24c87803e00640784c83870e301605d86ad180a32066408c83190e0c0c1778b30990f2c6c17b8b149907320457d8afd05e22c0a640cc81060a0c3c17c8cb89903565418482f31905301605d86ab0d5a022c98891090716301464082ef15a62cd45748b3f00f618c459980d50976031c7fd8fcf0bf64c5a640c0bb0d5a4c44602838b22122b945888acf040e2c1406a80c71902462c64793a50cf616043fa83e1288e2c02640c38b22121aac356866f0d161b2c6404c0581764424988808b0d561ab434c82f3060a2e846438c05041a01dc26080df018203ec41888df0932113c64280d51f921b2c850521fa842487c366945d88924892a10c5f70d964db6224921ca6b705641b95311811602ec35691090716354406a93111ac633449ad936d16561a2c8c5536d8c622c543fa8375162e090c98e535b8d5a0be403a8cbb098e030c3188fc90d9a3f3a988c0d501161aac5cf8afb18e631c460191050982030c7e486cb0b4e462c7e6858118fd46e6b248b229ff717dc2ff86cb1ff5462e1f785b8991b09d48884c81991e32045678b0516222b942c087f5040e031ca2394ff160132061798ba1190e32146468c05041a12f406285810fea0f6ca2390c307c23202884c3ed28f1323e64782f31625426e13b91149ac72b4417c8ba89aa331f459482f91989334657382f91825330e59582f9198d2b7e56f8305070e2e9a659c38719635864183830d159d32b60a48522981f1f0ca55495f92be303a64bccb3060a2e32648c145108e251c0b3827b24d52bd6036829094f3462c15a909a92bf30941828af48ddb2c1c1868c72870752f4183960281770e0c1c38383274a02ec17d86b70dd924be6588305171523f61ba88fd060a32b46598c91192e16943fa83fd29c21cc43b8895e91fb0dd45878b45171a442431887f504d24c7247cc3ef0d251bb63768692902f3f2422490ea8ddb1f0cb234383870636221d4cadf06122f5a1ccc5b303e2159a1c1c38f26da0ea41c19341073252fc376830903022b7a376c6b70d322f5c6c38b590702037c2608d4b0e6214ec6ca8423029219c6a2e849a87070e3c1c1442789a2148a1c1c38307520c241cc936d00da02ec2fe94bf084e58940a283771689109e1eb965f17190e0e1cc83a926da4d045ac86b71b0e109ca5f83830a72352c6a886ed1b29109e9a086b71b0e2d6488582d704ce01b434c8377017f2d6406f85a5041a29e40ae8d4b0ce20ff40a294e11086212444b88df10421a5caee84990936040c04e80fb084e3a5c05f881691cb56ec8dc43a9873233bc9b685e1164e0bf4661963b0d6e340c1d483830a72334c6688d110ddb5384211873526210ea635b8d030d320ddc1d44657828e5924212d35b02cd0ea66778d190ffa130406f85a504220fe45128cd30e620514a708843112e237c48b882106ca126c24c86570752040c376842526711b1e21f9146873336249b6806d109a1adc472830b062a596436391c7070614e41cc96551646078cafe46c791ca213405d87ff06161adc33786992cb618ac363892f128e0ddc935965491cb213435b936d00da23941c18539073223e41868b5115ae2d0c0f18b5491f3) (ReplayFast.packedGroup 6 0x81c3fa83d9081a22d44a388b1283a1b8c355800b0d320ddc67682fd12f22c7c58b85a501ca1cc493595250e9617940c24ced913232d40a294bd2bba58ec6604827840e1aac65c8a15142e339c1ff93f301ca33b43558ce70b4a0ddcb1f8ccb028a209a676c183031642ec6764ee18d56599c58d4cd1874202ec6778c2507ba240468d95d51987051c397820f0ffa0f644b0941f116a23dc4a38ee083cf334407981e699230fa466148498b4a515c3b9884883cf3244355800b017632fc806811f2bee58cc3fe941d0e2e079c2b68879078e0f2c6618b1905fa32da43cc20710f210320f3c11f040e1fa43f187c9078e103445a88b7108e215c0b281e7028a06d42be8ccca83b1aa4353800b01765074ad082fd141958ce1038cb919ce332c1ff80e50b4a05140b28843112e2084aee818303120c7475a8cd8abef002c1bb8c80ab431aa4353800b017650749f994f385fa283a684ccfd19ea11446844cd1801603cc668900dac662b9a668c00b01e6081c6408377198e1fd465f811f0e0e31b4b348cca997f33a465f82fd1641331e6638b2a99871a9c3f4832f2cb132461d0800b017657dc6778c251a16047c6368d1b07ba58d410787fd0fd21f8c0a296692b421c14a794c6d823e083c1ec857f12c221e645a88b7108e215c43c40f3a74a0fbc80693a500161a641c3837507c2334466182070fea31b41fd8771031214dcb2794f10b461cbca92891b1232210c0f78c9101e6059a636cb1918da32da123d55d2c910616398814507fe1fd410388971042245ca7e95dd030a091ab27cb2318ee0be466055d58a6e3442806d3a507de575435493a500160e1c1ba834d06960d2412f900ca5230514948500d99a240346618207023e1fd4383964f18d659a60a28731191d57560059371870e0bea2a7c451031a1dcc9b8854f099e0c74aea5491865e5242a58c193296157ee1df95fb078156760c983e72b395966ace83bf2cab066c155564fa22a09a488d554d9ff62b428eed54d19e1148e29191dcac7f226450a8a1719964fcc0a294bd2bba33acb1dc31d09c158ce60c82fd1825586e0a287310645584e3f183e12b3a580e0f8841299232bec6488b16ab3b1a9c3f483c1078608b419782ab00464fca806d00d197d530e6b18b9ea9631fa41f38dd9115a0752a08c7150f894ae608f8c8ea143196c3474a2583260f9c19483c092031c9c95c48ad8cca50d243dc3dd2ae521e6a08816490ef54943b883d3109b254c3d04849920224721d5c3ab07a60624a61449b8c22190a1eec65b0d210e8e359959c8743002c35d82fb070e21321b2c15d0a89002e35683a10016586c35683650a7e34621b2c6ad164e1adc68185371a22078e10690a080171ab41d08b270016342a0a0c32f0781040e61283d91a3502f63fa87070e95002e35b86ad0742340c06f81e30d3202f45dc800b0a72344426086712c6902f635b86ad1a06037c34c83810a76334c688809d898219c2005c6ad0742346410686b70d5a0e8468180df0b4a28940f1826705ae1a64260807702820ddc66983fd0e620514a7088431092225c46f88210d2e0d9c1b2849b0932027407d8e9700ae040c43d887910ee002c4568889017a0c5c3fe9625122e0e8c1ee41418fea1c1c1bb8cd30e620504a70481b82b252c42a543a1874214fc40d55eb802a008c06b481b83c60e841ca95eb0836206a9c5c4e3261105360a6938aab9b166c1f987caaa0f4c8cad054f3acd21f1a8e3d45f081942ee2c5937c8f23544c95c43a183c6541c1d0838d2bf90e86a8391c70ff618ac35b96590b4a02ec35a86b12176596c0f1869906ee595404c83fd028a1cc49bc926b0cde252c4a1894d1096225c48b88b929c2577458d8b23063a083c270840d2bd60e843c894f316325734573959583263ad204cc0992c91541e1c381e2a9e71cc40a2820f0ffe10243f487e3023e5684423884b116a252c206874b078e0f6438287c72b9952f64a385230e0a53caa58c70106e513863f487ed09c21c6438151ad8692584a882c047027942eea0e8315142a285c2ef49ab845a106438085de935326a44d585de9993070c06b41e38d5a078c6c445238e6a05243f487ed11ee22642914cb186620f023e8c4412359078e1c481e281331cbc47a809883c71ab405d86b50c8e1adc34c8cb1220a1f441bf8cc90a72078c5938d031a22334c26080df0ce1078e1898b1f1646078c58b4cc9a20a31ec3768c6b03c642ea3e8d3a5196244140b08751011638e40b08cb10fa233245938d03041a037cb194cc99c720c4c664834904d23ffa3e8cc7b07de0f841f683752c9e305a3a8c62b2a0d148e29194b1099e0c74381474d8ea21f443a6541d92fa25ec2ef537b8e5e1d3a8bbc6ad0d6202ec3484cb199622ee20b0d4bd1a3102ee05d86ad26f645dc178830902c22ccc2a0841b166d45de0b085412b2a4dec8bb80bb0d5a0bf4b359420a5174104224928aa6f745dca0e816126f602ec356917702c20bcc6958541083634ba9bdc54126f550768bb816119ca1504b1d52a588464a929f3c0c728d94ce60ca81d6a6030f343b887070f41483e0788202a2ef0e240b050a585f22c72636c2f918d933466688c02a01b2c8417c8c749987330c63f4c8381560aaa470d45711c251f2602c0e50ce30524338485d91422172472c3d712c119c621187350ce1)) (q (ReplayFast.packedGroup 6 0x34b42d287e90d32068c1e7818901aa19e4697811f0366213c44f88df11fe20842a78499028e34cc2278d310b1a13942b146799a561f8c2cb89010d9616cc87481f10aee4df469941b98cee002c05f84e10a9a4d0405d8b310ffa083c4bf898127e61aac59a87e90fc61c5c6488b2f16660f2420688b7116222bc44f854f167616343e487c507e61b2c57485b303e24df40dc8b368cef002c05f84e1268202ec3f487e305e60bc44c2898727e61c5c6488b47030a0a5433b8f1d15d919de05d8985130e4fcc5a7800b0fc6068c1e780d5018e429c33b8b530b2e240485786cb0aee16cc5ab81f126f919de063811f0afa41dc85783550f8608622a6c54d167e0c2469b454d85e60bc45ad44e187de4e921b9c00b017e4dc435393a501761f8c73996130692061434a80d504310cc688182b72225061633282a8817f002c05d86ad030a02fc1b989c313822ffc5eb93c509c20f745f2879117e615341988b9a8a9b1ff41ea820b0afa031c20688b710ae06dca368183192e2f22270c6ad1382270c9e286b717de1ad43f490a11802138429b8be52bfe10cc33d84bb2526169c95085810aea2e6c2c98bf889c31ab45f9841b17c90dce05f81850d5a1ad435b800b01760c2c4d989b117b2126c27083dd0f220dca270cbcf0c5642845ed867706e614dc2708bd286e72f3420d8bd08663166c2a641b987aa047c2be8878817f19e40dc81850d5a1adc00594bf12be25e405f8309041e1ff45b883312a2614dcb2f8b81081a592447d88b686631ab40dc800b030a52fc05f830916f2106c5b340bf8d5a002c3f68d89017625e44af93c512d21ad435b82d70d32361c5ac910b00ee078c05f8d9504a6056440d8373086e0cc4358c01701d6516a33cc6ad0372061435b800b297e362433c8309041e2dc45c688e5116a23dc4a39649170214dc5bc80bd0e620ddcb2b467980161ab40c281b9297e1adc6c38b590cf214dc0f18d948cf31ab40dc81851b1a106c6bd454d8e2e55ca0dcc1b90016061435680bb12be25e42a683dd0f2115360c2800b06160c34b1786ad017625e44af93c50d6e2d440dc86b116a61e34576859b22ee55cc37a930b16ae2d3c23386790ade15323d2c6ad07b91e36005830b061a2d4c05d86ad12f2257c9e287fb0d6e2d446c486b10fd21f8c3f68207023e45dc3c687c72ae616344968b4f16ae119c9ca478d8e0a1bdcb34958916862d54129935a8a4702ec1ee44e3ab0e1d3a0dcc0bb0d5a4284005830d0616061435a86b72c5e2d445ae8677037214dc24d8b550866540a0dcc7e900160614185830d03722d7405d86ad12f2257c9e2852309c62d3a291c3d1198e2d1a271c00b06160c345a98b5d0cee1adc5a885a501761ab44bc895f278a58bc3fd8d890fd21a6444e895306ee331c5a187a5168d138621992a4837302ec35690a100160c3418581850d6e1fa434c87ed2c5e36244af897916a22d7457687fb278a169433b83db0372590438c837716860ff4398814511fa1e341fa832f0e0613842718b550a462d5a3c6d2850f1a49f247ec58b16ae50cc5a7478d8e620ff43f486990fda15e43c68b571232138c44c96630e0506e63fd870703722d3a0c2c1850d5a002c56f8cb3030b1ab40c2800b070e0e0a0c2d3a501761ab424d81850d6e002c34c83ef07c20d241c3808b11f91bb63fa8207023e0c1e3839668830b1ab4005830d060e1adc34c8375274a0e1c1f786ed15fe061425f867726f13b4610394509aa3034c10c4ced80920232670c2b722f9336697e90b299a30b1c1589122998f0f9c60b4c97865e3ad260bc32f1da1164e2c9938a94f70cbc381497992f226641848a7a92f30c2c186898492bf257c53e83091335257e185830d130d24be1158229045a5352290cc1712bd0e0e1c1892e830b325c183830d162503ce260820d00ee0612005c0f3071e03cc005838b19010616211814728aa238c42388f702c613ec29040f3830a1504079495d803610da0c2c185001632fc20d88f1a8422c72384c7bd0d2906161c480f381e6002c0c2954c8743082c1ec89610e1202f20c2c0f300160e1ca6140f3801603cc0c291dd001633141d08d190d56341407286990a6e344c67c84bb1aa219c41be8cd4830b002c079818523b9209e0c58820830b03cc1d08d1922120e840798d191a1a002c66286ab1a0a03942d283ff0176309c103811f06ea584c66a929119c103ce1d0800b0fc61a640798217030a14dc2cc85b32a0204e4a5888f10d561b2c4808cc7104e1fd458a8b1f16462c641ff85a52c921cbc3b89362904f0834988918b05fa078c6604185904e03cc0c286ab001602ec3f487e32b3a25742cd943907e61b2c3e5495d801632fc6408699198e1fd4383895d262250842d2857b06ee25e41fc82fd196a32dc3988771276a4c024bcc7f51972336466583ff0ee21cc4b02495d8fea2c6c58e8b1923d215ec980895d1172083c206482781e644240c241e7a14a32ea0c2c2170742002c05d87e90fc6342ca808cef19ee0f740c295cd1a35061610787fd0fd215ec0c28cd3144a337c1e691c726010616383820f0ffa1cc4b34874b023a2514a58893d2602337a079c0f303ce3344355800b0fd21f8c640900d040e06142cb87271dc21f243fe941d078e103429b88b511ee0ddc67682fd23722c7a0c2c00b190202ec66387f5104e) (q (ReplayFast.packedGroup 6 0x51b605b81d4a8ab008423645898a064cd48e48588a8a317c448886e91e3d325e1f38dd89743325c5d0538d882a017c040938ca88b197c23754378866257ca19c61d0fe550beaef8642a8433aec17586b712bd4b6627984ff25b1507ea8f8029280a0174175541d8026006c04354118ae2134496b5275a4ea112481b5303a606455a0f5c8e703d536762e786429b1b36746c683150612342a6cecd9d16a52e2e5c583091a3136765bc830b1641363667496411b192576678962f1b3920de2e9895c8423084407d883708194f762e788b2a787170cac953b58ae21c1c9f653958cce119a9c5c65d0d1d4de63f487df0db14db63f487df0db94d8e31d8635047d4d7631b863d047d4cee320882590121b7a095c5f509f60404995407d81ea0b14412807c824b04ac0018124a6230a148c8530b84ea4a7a2f1c653058e178a603c3cd180d4c0e21f913c9927302465183d319254bf62f5933aa37b073c8de4cb3841a32ca972c7792c0124063648900982f1dfc60b52a78f0a5242952c6a528a94a7e2f795b8998f1dfc66352938ef251127f7c6211fdd4a46331961ca50b017ca44461b8c36590a93ec6e7020253628dcc4a32b85438e36491b8a14b4e1c24190e2a01f1adc20b927d11bd0af6852900f05794036672900d1835438e242847121c549f601093c4a01f0b5415f82d121150af6807908d057a429a807c2d3201d481e02f95c2a3f3011413c51f58c32129cb1651ed883e47a62c191c9921622fa8bcc47521b91576058855d0341443696c84fb22d53eae27c8505221909e62ff80d884e7598470a801f27ae5022135cfab04e609e413591f4a0df186c12f4879823e21e2807c2c105aa45f2136c26d23f24724135906e84db45e4800826d201d45e613c91789f9f13fc20f4fc59f8a10fc7e7495592aa3ff28f2c44908824a9a77ec09f1df9463e61b8cee99bb33a460f83cb19b945d623c9196a017502470a4ff389fe13cc8334faba0163ff4136906892ab400c7de8fd512aa3fca3b6c955231d09ce8e1827322e91806300876d1f5520964128230a3bf17c48e55179a2f209cc8e4436986d20d72569c50b15a5409e37386e9204d471e8e38fe509f23fb28e3c50509f6419a8dec0470a1e2b4a8b7c6e70e1d40268b7903b1fea09b4804516fa37a467c139916ea37b09ac13c91dea37318442fb86468b731fa43f187c70b721c5c9f95019a37240742229018a373111c9b6518ba31640ec2229034a3171124223926ea2f7015402991e4a2ef0b4c9ae51718882423a600c701180145762f78236a24740f4885c4492501440e8bd82c721da0b148bd4c5b98b6131425f8c4898b7313c25d8c5aa1af089c11d802890bb051c42e4d479afa35d461e8bcd1af6351c3fd90bb823e081cb3450b3a1920b4c8cf50a5a196483415d91a0a01b0f2c1ea8cda9aab0f3c6aa4de3822613a261bcde3184a0f2461b4f2b89f2457278ec5f70d213b8622090d69c27404c22392069bc70f541e58cde9ae30aecaa34c67a7ee59548df451f8e5e147a61ccc67079a0f6461c4c6798ce0f2c6b84d9795d62d726c3c5910f8935069e1848929dd34f604282909a6f114486e4d3382720772698c57f285d0c9603b84c90c561cbc0a3832495d72bac57683d3168d113e22794689683165c3e44b2d96822cb2696c58f286d348e03b85a71fcd347e2c085770afa378a59ac5972c322cd49f94aeb879a0f645754c97ab0a325c6c64cc98fd21f8c53dc59714f532ce107820715d9325e17e8d3c97432d4c5bc82ff166d2d065d08315168132460a38d96980304642764bef8b1a1f125e9d2950882417a5d0cba11a952f3e39889c09793015c8b84bbf80820212596cb43165a2d125d0c3011a3d2e6e2cc946696e307c42d94b578ffa1fec5ac4b4185fa348a596c2ff16592cfe1ec89c096772cec59f8d9d05fa350259fd2e527b92cee5c592e516b52ce6009802101a12cd63f487e328212cc623a848921c12ba62fe868c822304448f647ff8ffe103256fc7fd08192b4e087813c94f71c9c3e449c18ffa58824bcc7fd1e5525a62fc849a92bf186421949018bee126a47ec7f10fd21f8c33b48df8cc611aa458d2dd087e4a8a33cc62b20d2110494f40a3814a028c10140bf817e19e445886ad00160e2441a48b380c610da458c679017e14961c48c8083d71cbc21181eb0a4921de0528cc8904f384c800481b8cca0aaa3c8d1bd05620b1c91292150886407a3c6c0af040519e61c680be8cef4f7c132466d8e5e21da2c9c04701ae153e00f813c86e757bc8cc82b323050bbe1c3864883671fa43f684e514f502fe1b981b300160bcc1778acf017e0e1c0dc4373817e06cc00581b915a60c141c38ba0837356ec1798309177d06ce05f81b306e606e224cc8271085113e98195188373002c05d934103720bcc1788985130e4fcc5ae86ab16a21a9c3f48b4f0d2a19ec25d844f15da487c5a78b510b2616645ab84670cd9113e33d81a3018e160406a90f70b4e43b20dcc00b26821aac2a681b91662083c5a088e5116624f445a88f707ae2cd4599867b167106e600593410d5615341848d2d01be083469584bd018a591a0d9c0bf001602ec27093410cee06e41848a33146a4fcc3558d2d01be08343f487e30e2e34ac25e80c503663c7461441b3946628d49f98c911a4a0fec38b8d2b0d56) (ReplayFast.packedGroup 6 0x59563f684a70a693876255956508ce387429384b92caa08043f884b4acab38742959565040602b4af14e1d8956559404485a11c3a14549bf84672caa13e46d784851bea10f4b218e5cacab3804b3096438a5e12a41014e1d811212acab28e1c9b9b16942d085371b9938762d0937f08da02b470e8e9d1cd2141424285371b5d38762f884f90bc223244608e1d090a00e420f4e1d9bea080c297843d1cb912aeab28445011215442aa85572cbe119429b85ab0b52163429d85390b1e590c7ca84f90bc223244609667088a381420b84732caa59ac0aa8203095212ac29a95131c3959ae22280432cb3111c71c5643882e11ccb3596552c8659640218df3285e1aac3f94df3888e37cab2cd6552c86055409e8535021a1854b2c566b8112105c239966d090659ac28284c72cde1a54703566fa85e1aac3f9898f2c8559ae6fb966b285d59b620b8473011259b42829335151222f421e964311d217847008f57094e1fcab36ce9d1bee13e4a178a890d56590c3f9566b9bee120c2428ea91c8a4ccc59c9642accf3a9499a8485088e39c4a138e38acc310f47ab565f811211cc22295650aaa105c23593892c9e008424184851cee39c46fa96432666163434656598e06177ab2bd5df0bbd595600980250279153e007854eac87184c39d85deaacb022432f956508c6590c241964f8b4a14dc2c685391b46591e6d587071b51590e2228fb1087a111c7b1943f1c795596331865f2c8611cc2228fb10b9a5592b21c6630cce1734b2386bb088a11cc04485a10a6e16a429c86431c0a1fcc24185292c8636bab23d6470cc6197c2e684732acb12e42d485392ac9591e331865f0cce111404485a10972381429b85a90dae1fcc6ef85292c8713e47ca56418a4e141c2a895e30baa139ab1fc16f014558ee4868584ac6b197c2ef54739cd251cc72e8e0d0b9e553ab19c5a50b42027c32c8460ac431a4434a86ab10061de43f9873b1c39584e0c0955b808a556aad4c5271ebd19f63298ead261e19f2acfc0190279554625488b2aa5b21c49a6447388e60222a56c0472c2514f62d285a10a7951ce7348e452a723972287c5050249028628780a0a7ab16849ea45e18b42168c37384d688e717842e185a10b4611cc2238445087a38e47af805f2a7e149c7ca84f90dce135c46488c128e6168c37385a109f2135c479884102ba05dc752803d2b5151ce5df80851ce200ac242841e9f3b011ca964ec78b42168c37384f51d8e567c26b4ec78b421e5c27a85829c1302a401444738bee111c21e8e0928e617ec2e385c30b4211cc70b8e29007e3a2c71995390a4e384421c8505266a006446093d7121a141c9ea8e349d1716842d18ec688e717ec2d085a31d163af401f84731eae3b1e27c86e71f3a4eea239c03f0b8e17142f08ec71cba0b4c190885f08e613c427f85051ea23d6c0508e909d8f168476393bb117a2304463890d1d5a3d443758f5b27ab1e5c2c14ec789fe14147ad8e9102ee46f2745c5fb0b8654fc02f8527295a3b1c74585052aa63a72745c03f0b8654fc293805f2776231443895511cd24a7c745826727aa3a72aa8c0410a760212a56c05f0bc216842d184f90dce135c46488c1083e4cd4015803f2aa239faa39c5fb0bee17842e185a10b463d8c76a8e3d2a7e00fc2938f9909f21b9c20f8f9da77e135a704c5cb0b9217142e18485090611c473b8e071ec638f47bb93890952010402f952326fe02a401494ad02fa0212044c0891c1211142418fb50bee3ee2704c0891c12111c222843d090a120424184711c823ed47b28e7b1f5a3ee47bd8615287e129ca9f865f1c9614b42aa87f326661ee43464ead8b4a168432984588a7b025422d4089a8e63ab401e8447088a10f47208fb51eca185402f953f0a4e3e7427d96191192230420f85e10bea3b6414680450c9214f4044561d835a1612b0cc5a10b46040426c5473a8e6111c7205613839a5092a39c043087a3d940bb947282bf17d40af467f8f3217ac33f4e8f808a01747475601841a01d49944e038166380aaffc6ad0dbe1b7430a954727c64c3433080b308da1ab4203930727d21beca8186f90e761df438155cd80d25732afbc3f30f9957be31d86350bbd42d640686ab0b6607d425a4a7994f20b1415890b4abbb004c01080d2abab4b9c13255bba1ea10fc86a47d1ab7611243e855cd8c4210daaddcfff087e3fdaadcc53b0e890bbe40786ad05de50549d28375070e0fbc1f08f3d2b124d84ac955858d5a4c7cac282e6ab3b17342e28648a897515ca259514a9470624a3494a32a2954ce2f9953285df0bbc2e185c50c7a5672ad0d16508ea4542aced3a50d5a0dd41f09589055a564e17382e901d6098aac4c01701ce098c98f46f98dfa1be43f955138e761fcc37e853485df1da440784012a26577c1775513a74a1ab4a89876929b24c7c07394cf8766533aac3ce150dc2039c174558581ce0ab2aa3d3d30c2a22cc034931e910f0604ae24317910e0c5a9f8c80f27e1549630b8262aa270b9c1748061050a185ca6c837f04c54f1e3b493c6aa071bcc37887f2a9df0604141808aa9b30a149fa54d58ede15c43cf54d3825e04dca0254c390124da25a4cb85079a2d22a5fc5f70c851cde39c87370bbd350e1c8838d0c951d6e6a1875b08b952f626586ab2963203436f5491841a534aa44c465096d)))) (q (q (ReplayFast.packedGroup 6 0x17e43954ac18d6610bc25a41518a7212e414b84b5085e054214bc0890d56129c122c9691be5054622284b9096a14b429d84f1024214e4044844702a21fcc1228f951c7213ec2798ea51f42010c2d59643021206fc09e42458cce105c2fc8b7c82a307dc70285b30bf2190caba9320824302246e187130b42022437a86f70dc6168c0a88ac10a762fec6e09503080e101420182992a8a38046fe8dfb16e234fc6a98d6f048a041c26f8121052e3d326e0c5a10d56323e6f784c51b8105463e981ed03ca16843ed80890e0a054429d8b712a061aac6478dec96e30d4c6fb415181121bd45b881512caa540c27d8e0096e316846f58b709bdb2b742648bf89bd7022438287db03ca07b43e98ddf8e96252c425844702cd370e25c84b30a7202fa6d3c0890dea1bdc37184c50d8a16842d18f731e5e3e5408384df11da235c75696330a7a3ec478a94dd1ce134ee20b85fd2c69329604485fd170f120c5c2c4711eed06660cc8028970307ec254856a96fb51542ef4b7197c6131c56e4b659b82131c5c44af395e62e1c2628b6495e7131c2648dbe9327264c2d084c509922d924c9c5a11b7e131c5c347c5895e12c43f681ff0a6918762b185650fd2529a2abc57f08e7047c23944ab833e514a239c1e903ca07b41e98557036906ce935931b2cc9022625585a30366022429f84730f8a18744c7d6611b591f1625c83ab0b4636f42638b848c3b02242a181b30b4618745f084c715b518760d98089101612e423994e50e060e2c30e47038b4631342638af28c3b06cc2d1861d07b235dc2638b548c3b047c0f481e503da34c42abc853108e111c0b14473836611ca1d5c805132502260d980890b460eac239858d0b16155cb3080890b46599a2abcdbb1b7a1c1c6d644738b42168cab28db6875706cc2d085a30c3a12ac25c83ab2952565a1d5cda503671f1429c853b095611cc04484b9036620141d587030aae263c4c9c58d16e24b924c7c5a50b422a4c6d38a91095e12cc296842f040208fc3f947038f8a111404484f91f2a10f4ad445578b4a168424d89010d5655ccb278da6875712ac044848109f2121423885051ede398474a91bd1ed506ce23987c50a7212ac22280890b4a12e40d987e30b5220342ab86430c2a12bc20d964683671f1429c853b0956111423980890b4a16840f284b9131e264ca728b7d1b522f9c54c8a9b18a2372408f857f17021fb43f483a3036613943818d61063a0eaa5c0c4af0966149c21781fb0efa15aa5bec70717d2314c08f84e2932737043838dc2931f106c3e2cb7d0a7214ec29b844513261f145ef8ddd070e32923e2c5370f8a16a45be84ab0a7234ec23984010b4212e426284c7131e1aac5c0858d1bbd263e29b85a1095e1054296842f16ee263c3f9877d8efa1e042ef4d3b8b4a368c2638b6c96fb1f1429c8537088a38742c6858f13262df459fc7db03ca35d46da8b3f18952df629b85390f8a111470e89930b1e16343ed81e5098e2d4c5be8b3f15e12e0622284730fd21fc435590a1285e120c7d849939b66131c5bd47c58a6e14ec29c84ab1702169425c84c5098e2db46f585b303ea2de43abc6ab096512ae222847309561d5c29b853b0a72264c3e28d3b1c3a169425c84c5098e2db420b966b08c637ac2d981f103ee263c5bc96570c6e4e0c2b34deb901a2de269dc4ab0eae14dc29d853908361f1625c847301122e042828d3b082e16942d08be317ba2f9c4da84630e0e2fa440287790b661f140fb96209a7711142d284e31b522da425c94ab1afa132417e8dc51a7642d440695fe970311146d98bdf264e01dc5b04993888a02244c985571b6659b45ef44f58be613d43cd916e932711142408fa08eaf12e42228da5095652ac3ab8b63082e11cc04487db0b4207942d184c5098e37ac2d981f10436085cb308b8116fe264c5aa8adb26fa2bcc29f90b508c6177c5c186151f42138c0d789c09bd71f6c2d081e50b46202c40688051bd637946ca8ded08c61a344e087992cdd2d8e2d18dad0a7e15046dd8be1264e01dc5b147579b4a12ac20b8445011216842d184b90aae59cc20d8a8d1b6e36ec231880b0eae16cc0fb8b63099236e435595ef0efa1fcab39c4f109721d1c3838545043616cc40688052ce336f42628decacdf1e6c7d34da58b4a168c5b7cda50b4616942638b6eacdb111c9935657882e156c2729656acd7192c32486152169138e3ed81e503da1f4c2714e1d8a7614dc2d08de117e24c9c03b8b769bbb01ec993455789fe3e82255c4ab0b42168c2ab861d9c3a36da2abc5550aa2155c255856d08e602242d285a30972162c2d4858d0b1e18746ee841b1b95377625585570aa2162c2398df3097202242b685550b5216342c7861d0b46118cb3586ab0d1a59b42628ddcacdb120c27c8f98acd7168c25c84b504021fcc3ab96612ccf131c5c28707170559862638b749be7111421e8f5e8c3b105c2d285a31b4a2a346d68dbd189a118c3838dbb0e6e150c5f0811f0c3a0e8c25a82010fe518760f285a30e060c7419783ab1abd155e25585a10b4618742ab8db68c3b59842abc5570aaa12ac22285ab0b52599c25484a70c3a548ca9f8df30405187630a861d1c0a1fcab33c433286e18547025661895655962d085a31c3b131c5bf44ab895655942d58e1d2cbf02c423653278fb607940f687d3264d) (q (ReplayFast.packedGroup 6 0x1f4c382874b129a22e40f28adf078e1bd42d083a107ae0f3438c8c1718451c662d08bc71ada138e31584e31f2a13dc7d041a98fb616840f287d30b4637a46c98de7035216842d183c707b20f3463092ef1ad112b63d0945f15bd11ce09084b90fbe1f8c04486f5095a11cc0c393090e32171c3ed81e51016203440288112abe058c4c7853b0ffe314c6278c31187a314431583cd13811ffe2e785c70c862b6c1bb8af30ffe36cc5f38c6d1af91ffe04487050fb607943e9874b129a22e459f8be5179a3b143ff4b3f81121c143ed81e503da1f4c125806d04892bce5f48dc9112a32a256dc0890e0a07943e98d4715b636d45f48dc91a9e047cb344adb81121c143eb81e903ca1f4c1ec8adb1b662af45f34adb8fb60e8433a498f8fb6168c6d68dbd1b7631341d08d768e331c6404444ad895e2e0425944738b52048214bd517007603fc9db412181120a5c28985a30242263c23985390a76022414b8513095911ce14b80890a2604842d0847316ed18762d085391bc214ec5f880890e0a1f6c0f281ed0fa6187470e4473824211cc5b048958c62377233acbdf01121c143ed81e503da1f4c59f861d8896092a239c089052e163429c81210972131444a8b7908e61cac33a861d2a05225626286ab16f119d6044872b0baa1a5214bc12101121c143ed81e503da1f4c25c85b304360a5c29b85390cea2b646ef8b7a8ceb12e42d982970a7214dc10d84ad8242129e04487050fb607940f687d3098e2f7c6d9807704950a5e25c85b30436048404487050fb616840f281ed0fa6168c14b8b7f17ea376c29f80770496379a14bc4b90b66086c0f8812101121c143ed81e503da1f4c2d18297098e36b45f080770a7e092c6dd4297897252ac04487050fb607940f687d30b462dd45aa8adb0a7e14245c19319030e2d245c34121895a12e4090874709e20a5c2d9821b0a890a5e14b8121011216842d184b90b1a1ef46db9321098a379214bc4ad0e8e048427880890b42168c25c8af30e561bcc37882971bd2539463284a70fe6077c2008d6b1b320f2c33a44a78b460a5c09086ab2ce10a5e04484f1095a1d1c579872b0de21bcc09085a30972129ca72829715de15ec44a86ab098a318a44ad4e50fb61f4c2d187f303be100461a8c41260225644a380bc852f022427884ad0e8e2bcc39586f10dea1bcc37195810b42168c14b87f31c0237f408384df11e6225419383d30ceb0d346ff42978d5613c4256874702421f6c2d182970a8a0e841c484c51b290a5e35581210b4636e435b87f1011213c4256874715e61cac379942f052e369a253c5a10242168c6db808909e212b43a38af30e561bc437985d50cea1aac3f982010c3a129c72584851be919d62d085a31b6e02246f295910cea12142388e7726fe3dda579c121011217e42e182452a7e37ca577c5a318991c0e37986f52611155e0cf8785078112b609085a3095a155c381841b1b751c0e09080890b4612e42a1875f17c213149c08bf68aaf048404484f1097253940ae85450ebe37cc122953f0d661c0c25c80890eaa2b040ef85a3083636f42ab8d5e95831de42c687f303ee16ca4c9c3d915791abe30a953e895b04842d085a31bce168409085a3097202243af938102a337942628db6824316840a881210a722d92239c5fd0bf21b5a090c1210a7611cc223843d2b8a38a2239c4b902a24e044c94121824207d425c85b30e8e054410084f101121684256852d2a061fccaba87a90e5617e436b8af2848b1114b2c4151824208040fa84f101121c143ed87d703ca07b43e984b9048a540ca72853b0a7216cc2c6856d2aea1cac2fc86d708e612bc652852d03be2b040a84473895237ca1d1c4851ced09160908089095a09143af8df2848b048425680890d5609120b1c48109063e9a090c12109e2022425c85390746058c2538297096a149c29686af090211cc30ec4831c0d129e25c84b30906329435590a11709058e04483a302c614ec09084b929ca1c143ed87d703ca07b43e984a7096612c435585270c3a12ac2b68ac196e22b0462784c915dd2dc65f48bc5172e2f941e9862b2782588c3a444a78a720e8c0b181210a7612e4a7287db052e12d429684a716e22f8c5f48b9707422f325f1c0890e0a1f6c0f281ed0fa62b046298c31187a0f345c3c24b089625e25b8c401295615543f94ac18e0a4ae255ec57f293e34c21d1c1210a7212e42c68abd0755058e0908539097253940b183a30b1a2af62d981f12632149c55e43a3824212e4a728163011213c429c83a30ada16cc0fb82972a061cac2fe85f90dae12046e284c916d10e8e09084b929ca058c29c83a3094e2af614b84b4894f14b425381de8747048425c94e502c602242788539052e12d4296852707461abe2fe872b2a06380427d8b70874713c41d184738112540c39587f30bf215542228fa0874702242008e011c0e13ec2418df727b20d646ff4163811213c429c853b097212cc25883ab0d56149cac8861d095615b45c3815197ce31446e484731ac1048625c8ac10b4204840a884b309621abc35584150a4e14e464780890a7225a429d85a102c632942628abd0bbd058e2d081630c5636fa0b1c0890e0a1f6c2d081e503da1f4c3a48f95088e252c27d884b02c62f8a0a8c417024212e4278808902a213b42938025096a0e8c2fc8df296fb) (ReplayFast.packedGroup 6 0x313a227c3d3089d32ae24e8e14982f305c69582f9169d329637c84ec98a7314c5824c8f8d223502642c7af1e7931967d7848b1cdd318e1e6951898c33cf421b4c5b891611e47ba4c59891211e47b64c578d56481a62ac65b0cba1fca629cc9b05fa3212607c0a3241d2ff6607841287071ab45fe416187060582628c3d515f1313e9e285df0cc20ba2626cb5b16220c0c5944c41a96a237c6204c49a99e10443f944258e6a051c212944e98831b841734b8b83ea0ba25a9d5d929ad25764ae8b8b2c5e46ca577caef21f62bbc24190ea966f202409042f7966e0be417b8b52966f34bc1878b36986b02ec8504bf78cc22fda611c0950195305e18782f71665303e0fa82ea980b57640694bff8db602fc34a8bfd90061b7a5e8cc7119ca0c3c58e4b6d96da2f425fdc7e10fda1b7a447c39f111e0a825fcc2d9073e32da5fbd361055202ac1754bf5828e1094a864bf38cc255f25f6c00b0db12fae5f58afb00f62b425f5c07900ee2e7a5f3c74326b52f962a88c0097c705f436145558cce15542364be1893a57325efc63b0e6d2f7605684a108d12f662e785c70c852f362aa9394978f127421b4bc58aa213b243ec2bf0d0a21f49de4bc183120f4c0db4bbb8af24cda066c095036211f40664ba58bee1b443464b9789fe3c92124c88b04421ba407f886510260924ab54b878b9e171c3244ae195c22eec186830917fe0bbc5ec4b858df60cd25c0c5a703ad2dfe2e3868c96f317f43484b778be639f25b7c4f316dd2dd6afa841296e30a1c48082ea96df17d47924b6d96da2fcc56c838706262e925b6cad9176a0bbc1798bc096cb303c9d241418efe05025b1d3c30c892d26a658366967f154c27349b794ce299401449b5936e26d40144af390fe1bda577c48509164b3231fc65f08d918e631c863f0bbd2ba65338a9b15162a7452889b7041e0c1e3fa830695b74e7c1014ac1890a11e47b349938bb2172c34a498f8fce14d24a6c5d30b96190a30ec4830c3923961158219143122e62f685e70be24b82415c5e723bd032601b82391056032244ac5d90b961a3243fc5d70b921a32405c5cd0b8a190a3ffc407101a1ab43f947db8ffa051ca83937a8faf521c0ea4719a7e61b62381c4cb28cd1bde85285a71a811b1624e943e8d8300d40d580cc8d5335fc4374675867651b4082461d92d6121424090f68b6f1d7ca1445b18d4a3012271c6550d09088e11180931025137605395e8895b17cca7a916e894f040427e86e709b9126624c913109f244aa24cc50509f64932239c09308e616dc2da887f053d11ce11a834310ce16ec48f829e86870d0c11a43a3901e1b621d0cfef01de57321ccc195042e163c0ec42738ae2259a122c573293907a624c816482c7101c35a87f282434fcc36f40898b461f4c0f681e50b4216943ed80890e0a04840b18dcf1b9a14ec29c8bed1baa07a495c8c5883d316940b181210b42168c6e785391baa14ec5f68895195607a41c38d8483d3168c2d081210b4a058c6e78539097250e46eb8dd503ca0e844a688b911ca34020cec6150865058e0b18537094d058e0ce82450242022425c8163042e50e4a7281950e061f7c2b4872b0b8a4e24a49835903ad058e0ce82450972048404487050fb616940f281ed0fa607a44028779075616cc20b81f10436159c37a83990746058c2fe87bf04e6385432f8529004202a42ef8473158206a43548c5b0afa3a840d58e6c8747153c1ac8e150f950e662718c4883d3067412284b92956048404487050fae16940f481e50fa6129c29d839902c60e8a1ccc5fd2b221cac40686f30dea0e62253c1211b49091609085a50b4614e45b7419d824202240ce85390ebe37cc7728244833b162c2d281210b1e0674624841b18a906762c6858b0b1e0672239c1210b4a129c5b6419d88e614ec04487d303da07942d287db0e0a048427184ad0e5617540ce44e397ba368c95c8da8833b1a5406a819c88e702242d187d303ca07a42d287d70242315c2a284730712360a256c0890bfa17140908ca527120672239cdd31b961c142bf899307b22fac2a184ad1ba10e8e6248d731b562f744c98da2833b120c1d14199833a0662232c0411c11118e8e4858483533d142808e8c82a352943d0412182a2048404484b9101a20142d494a908c62ba40b18121101a202c2d181a909e214dc5b18dbb0c5636e20d4c151024212e42d494a908ca16c44088805101a202c0d487df01121c143eb81e903ca1f4c39585f908e614ec2718df30a4e061c36086750c3a371c6bd8c4f18da2f92360cdc917ce35f46d98c39157a314230ec62b0cea3e842798f9489c7022409087df0fca06a40a8880b101a20142d485b1097252a423284730e5617e40ca96431be511ce39585f90b4636ec6dc8dad08e62bbc0ca93092ad24f5c71881d688e7168c6de857f0c563e821d0c0890e0a1f6c3e9874a82a304842d085a3101a05442398121100a20341d087470352022427185370e55138e04487050fb616840f281ed0fa617e4122853b00da092c5fc4473824220141d087470352022429b872b0bfa17e436086c51f610e86090880b0b42203464741a982421684239880b101a323c09088051016022438286f708e620440d485370c3a20342e785c70c8614ec2d485a10742366c2628d7887431bd42d083a11be2138c5fe43a18fb6))) (q (ReplayFast.packedGroup 6 0x17242eb841703821a3c37b8a9b0e5e2a3a4d7c2170046005406981d692db0f9ca59421587f20fec1ff813f146a085451845498b46168455a44d58ed61dc43b78da5144a26bc4cb8abf15862954215c62b264909ae3818325003a005404295d30e0a085c2e485d1082a105c48b89430856060c0fd939b09aa35e425b90a125d628d41f6837506a20e1c132874b04d6282a26ac9b9028e2a82215c34d03b10c9600e8015010a574c20a841908561154211832509a6152403b899b09aa26722a4c415083227144e184d58c5619e42a4929889a7105420c90470a924112192c997157e26fc1928ac288ab176c2e485d70ba2105420c89bb1572265455b8ab500ee18ac6be86788857176c2e485d70ba2105c215842313762ae44ca8ab708a701dc31590528857105420b928a883b105420b8a4d083a25cc4c687030b3214dc4cb898b0856265220eca4d0bb6009c00e85c90046175c2e88015082a105c20e89a5137214dc3818599137626fc4da842b884611442ba9288883b2934278801d002a105420b8419010a14dc4f88d9b13ca2a844b68703027201dc5438aa30aea414483090471fce115422984d509a610a4215803d083a4e8a4f8c4f1082a105c03b89f10846078c8208d99208e11d454d49f18a6e105c4f487030b322ad454784510aea41424e3c2bd003a005420a84170832271c56589f10e0604e42cc8ac50a361c1429b8abb14922b245268aa91342021454e842300ee11448204a498e5e1fec3158749129623ecb248aa91af2292418089a0857b068c15e8a4b15390c8e20b8af2857b068c011801501ae36a42e485d70d2a14dc013801d0046175c00a8a9b136a2a3c50d87f5040e168c0a3872f19860f6c09f8a35055628e41ff82bd07c229743b881892a120c8c4508a87123a29343508a96857b0af41c39402935f105c20c89ae9b53068c525c5c90bae105c34a95eb0ded27ee204813f14620dd41c38a4b13f6090ca7e49ff882a1064397873113fd0c8e3528322842b064c10a4da78ef61f22440c6ef110136963b8876f14c5368e21192a494df037c06e8a6e9b372a7c2cc89e49b332ac42cc89ee9b2b4e9451a41a7807e17d423a81a71f25093e2fa824e9103041c193c39f064e22049de4d9383260ef26c2c03f1b0713e42564b75902214ec9784a838b46168426f4a7d8bea3ca253bc315060204fc5074473806e11ca501ca070846280a539c65308ee1a02350c6a10d3e29be51c8d79150d29ae6bc8a44945b0ff41ff8a2c946b04fc51a4a4d882a105c35584cb095d20462c68986827f04fc52688109397033c10c481185de2044a8089ed070e0c4c4e54a6786de098a4d7c9bf095626ba526ca4d027d29662a58a50949b068c4088023002a0bbc06885c90bae105c3488a4d0dee286a526c417061a1bdc54b481190220bbc5268e7312e529369d28a4d07de2682526c023002a068c067897d274a17242eb87890d1e0f84408821d0046175c5ba82ad28060862136c36f0fe509ae136826b0f3a402250bc477255527fe4eb854b13d1277e3ef8412936f1fec3169600930f105c20c8e6690ab201c1f29603237d1a5e4db89e6875743e407a906c827f04fc3568a7c827f35e45358987082e106453e8a67097a04fc52c84ab14ee11441d58d6d142e105c2d390dc8757299c20c8417095629dc2288987097a285c6b689b321b904fe4c38d7914d6299c25e8a7d027e1a5c54183ab10aa277c3818a7708a235b450b89b3882a105c6a090cf0da210fc870485594ce261c00e8023002a105420b81a30186034420d8d4114de1b442a089b3010a01dc7e24697827e261c6bc8a6b14ce008c00a84170ee21a5c4ef80d10412030c2c083d31b06437c4278451113e50aca5b8a768d2f105420b870314ee11442ba92890836108c537853714e504fe4c38a670d2e2a0c09f82091b26277a34bca670b2e361209fc56d07f635e453584bd01be169420a841708321dc46c989df018606241e994a31b060a4c4278855113e23fc410869728ae04fc07d8a7728560b9c2b587e70a6a29cc0a48a4d04a601e44ff4d938b32361620d8a6e9b07030c5e04a17818a285a69bc1390a3529f653e8987061a285a1d5ca67130e008c00a841728720eac4ef80d114ee030c69b47038b1e1c0a6bfc3d32a3135f62a490629af31adc20a841701de12da6bbc1f903e607626b9c6ab095d26de4d2801d002a25cc04289b6991f2aac0668c8e936f01dc4db84f309f63f9a647c41b13c526de20c8fe50a024182066cd6d01991c0e0ca94b6819b519c3818217003a4bec0ee92f729264f2caa980cd0836009c00e8023002a2a4c54e8a5d0ae2323c1e69477136d323e20a925f088240e2066c6bb082a105c20c8789191e3504a418a93150e14d454784d10846497494b90d325364a1c822802d05aa1a0ca4080cc991f008c2eb86cb28ee0ab41748c8f146b261c50b82f31469323e647897d05e22602647c30929e52aae4f38aab03e2323c4c8947714de35be1848a20991f35b42e485d7082e323c5454aab9ada2aaa3e7c0ef0f9d35b6011801501a52aae10b81da94a7294c2a58aaa909b1dbca0687f50e0e23fc4264215842a0fb40ec4d6b8426539a6b4c80d282935861d082e89abf30641878ae69aa7084c99c4d479d7652d47724d3f8fe6156c6524d318f721eb43f94d2f8bfa) (q (ReplayFast.packedGroup 6 0x6d640884d3036a0914206849503062a2c2b984150832135429d8a8f09a2108c2d3929689ab262c54581a3004e00740118015010a26d409e811f1a451256206848d048a03340da442b8ff610aa066c1831516278c2cd84cd07e60332206c245064b2a1c6bc8a4d14722a5c180898a848b06d412284cd1af2060c20d82db932228f41808aae848b09142698577036a12e40c68a4d05b60bbc192945711c2241c4c08a0f10b20f3ca8a4325931a28ec1798a1e85b729340c18a350796106c2bb818d153e512c4c842458836060c4f3859b07e62aaa0dac4d3100a060c0118015082a105ca1c8245295616cc51a81f50436034425882db036a279c4f289730ade114425e92aa836b52ac0c18577036a264454f80c3097a43a20daca35079615dc10a85db0b92175c2e881b5075a26ec19289b8875b1ff443c42db842a1ff40c18027003a008c00a8a8b13c626d42b983cb10f10916a1c84d3100a08542b68245092a0eb454b89e3149a2a1c2068a390d4a039416d8a350ed602fc36e42db831a1dcc2d083fb004e00740118015082a10643fe820b07960b6c547854b0a762944b1889b4881b04fc4c5830914350eb61d6813f092a15b4a1c84d30306176c0118015082e034485287c32aea10344b98309139d103610a813f04160f2c26a43ad848a15b4a1c84d3075a29044e98a4d1476515c48388590fee28d49f38a0e875b09142b6943909a60fec10a8417075a27b44ff8a4d13ca1a9442487fd0d3e28d21d6c4950ada134c10a87f7146a0f2c9768a4d036a0b6c43d8aa085b71ff40c687730b420fec3978967120e22bc453891b05b60eb20daca350796082c10a87fd031a14ec20688b710ae22bc0da9457023e26e243dc4bb11c11fdea1c84170d3f57ac3fb45498a621d1224ac2450ada50e42698183155e2a2c4f38a4d153e515c4838859092a28f447084bd1321125609f93e7144109162b684d3042a060c20a84170ff6091424a85490d321a7c2578a9e892b08540c18415083212522a4ca8b07f6212454f8d79147a0c044c84245842a1fec2b6943909a61dcc2d083fb082a105c20c824513c627fc2a4891b109222bc4f289670f8a27a22a4c415082e1a6434f84af13c90916a1c84d3042a105c2a4813f146a57ac12287f7a14a1dae3e193a488a7114c87342458ff615b40c687730b420fec013801d0046005420a841708321a8451c8679115e259c1228a8f16ea152c3e289b514a22a1c103961a8cf31fec20a84190d42246c2c8c72f0e6229645474549842a15b4a1c84d30306176c0118015082e082c1e580d10a9242943e1957509ab135445b8ade89ab0f2c3b9841909a9152618a898a89ab215c45793fd048a047427e913889a7060c556841b15251256397873114a5115620a84170832452c8aa848f227d114e27c90ee864b105c20c951c842b060c558841b1535060e0c1899d064a04fc5228215154e29341808ac6883b201453d43258306267410a8aa71af20bf45224215830626742a089c5042a1074561801d002a105420b85970a6e2ae404280770846134c82041838306085420e85db003a17242eb85d1002a105c2a085970a6e2ad44dd8325149a26540428aa1098201dc547845120a2413c2448d6d13650c962eb85d1030615042e485db0a6e26ec55b862b064a007400a8084864b08542a085970a6e574c20e8417132a115403b9052830715040c18325134a085420e89bf004e007401185d1002a105420b8597136a15dc4b780d1098e030c37b95bb1eba43a20c1c325042a107420c81470e4e114c4f582070306210c26a4183842a1074192845313d6081c0a385a3112e23d424a9649154635e451f83ff1042060c0c48a6320b63ad4b318a54892b085422980db0e4e10742e48415082e165cb248aa3149a21ec25b4453842a1c9c0a383250e5e168c20a84170a920af42c883f90ffa58940b38bf5078e210c4238897100a165c66487c90ed61dec48c84531042036c24a84b714be0f2c4f244538316114a2c8c2bd028e164499e4549864a08542a488431096252c47a950d0e5e16443fe8ed68b230af444b8727028e168c28e841d004e00740118419027e28d4200880707de165c10e851b0f920dd43bd8a2d034227ec56d818d291d152610a8727028e0c9420c82bd09ab165ca45851a88a7060c0c689db1d6a416c18e966513ad10762c88986864b08542ce84190e4e34da15ec207041a25ca10ac541042909ae8848a34842b0af44e3841d003a005420a84172ba602143fb8215134a25cc4f690430c5601dc2d3906920a611d44f142158fee007400a80850a6e0af44e3841d2ba60c9420a84190e0604e42cc84d50a92146c10a84530e0a09ac4d7820d1336265c33c8575131526be20a89c3137e18ac33c8f870aea1a823fbc537138e0af420e832509e210646cc89c513de267409c820d04d6146a192c7f70fea2b1a135c703064a105420b89af03f609ac34c84b7154a26e44c68aa1154e18ac03b932884d71c0c26a82150a920c94382826b13e2114c7c38a0b0c56266a505c0dd141635e409f83151549282e3158a4093e3267455380dd14d509ae38184d5135e060c10a854904d627c40ee80b708a6271455c899d158e051c03b84c9104220c641880fa88a7007400a80852ba6176c2e485d70ba2105c39789bb132a2adc22a845293e3) (ReplayFast.packedGroup 6 0xfac0ec41838e72188a0a8c0150efe1e0caf7413fa04e40bc3779066819b17dc3464027888210fc81d4015802a009c53b897c804f005417a830d061604fc4c04015802a0e3c0138151019a0c0c4be40cd819a00520a8c027002a0c3c066c38b1469009e0668151141227e44bb8015004e269c1068539149a281c5018424819b00542a180cc82a30dec00a40cd82a203344d3415180f601dc4bb40cd80f225ba013c5430029008e3f487c8803b11249094015836a009c00e8023002a033429d89b5082a1064066854b05b606d40c181510b362a2c2ac8a5113160af44f185a107fa0514537811f03d10546066853b003a0054042821505b606d40a88183004e2974545898b064a01dc09e83e309e6047c7f343e3804e005409e8696842b033429d82db036a05440c18a5d1516156410a832513c615cc26a43258ef620141f5859b2b2a085c0c987c9068e076210ac0cd0a760b6c0da8415082e1064a1c87c5064a2a1a066c1b5082a10640668a8f07c608545438423251e13044c54325836a278c0c18a8b004e00740118015136a04f408f8454842b03340da83e3149a2a5c4c58215083218ac26495d3258903360da8325019a0f8e0da818307c62a2a066c1b5019a108c54740cd891a0b6c0da8183082a10642d39297151615642b980cc85b706d454e8559081a12f410a87070fea134c2d284910bb617240c1872b036a105420c85710ede535416d85d10cda254c2498591122d103620684bd0ae21562206c40d0bae176c2e481830e56124425e82150e0e19b416d84d30ba2124c3fa85a5036a105420c87a112a6245c397873114b206d4547466d9f52169c7c545d1882a4a8c2d39294881b12f410a87070cf200742e8840d027e09942ed85c903061cac24882db0ca612f40a88415083219b42d39295258e17b48f884fb0442183c8ad833b273a491a336c4bd0bb617240c1872b02a2105420c92a325ae4fb48fb85ed06760884307939d24a5103633c83c7097a085438385db0b92060c395841507b2103429d869f0b4e19b234fc409042a12f438384910bb617240c1872b036a106496384fb15d110361ec83c7097a0854383840c8cf30f1c25e82150e0e105420c854b06ea28d41ec840d8cf2169c20646798bb617240c1872b082a19b664795d31161175e3b78559836a054420b841914ba12ac54944d3897a176c2e481830e5606d410a841509a62a745438707149a574cadb44d3897a176c2e481830e5606d40a88215082a105c20c8a5d153a2a1c2558707149a2a4cae985710b4e22c2206c4bd036a085420684bd0922176c2e481830e5606d420c92c707c70f8c97844bd836a060c5454491836a060c2488a8a892b13e494b449187c6125404484b90bb617240c1872b036a085420a841708322a7454987f50e0e1dbc25e84d1151e152c3e28a51150e0ff439884912c0912f620a8419087a4a7224ac5db0b92060c3958417092a105421e928c892b06d410a840d8e0e2a721f1c1b502a2105c20c84ab14b90c8e23890de85b7105c95885a7257509ce398874a84d70cf43e4424589f249ca0ddc7e70f9106d620d826b030606d4559815114c228d41f293a4836b060c20c841702a229842558aad081a09144f381b5042e06ec1358a3507c651da135c1831ade26420ddc9e70aea1e2420b887f0646074c1358a2107ae06ec238926c84d7279c3c4832303a63652122c7891b5106d60c1815114c2279c1f38aaa82a3060c122826b04e61034135824504e6060c0a882150fea06d42e480230bae005420b82db0d2a034c6a042db93ce17242eb841705b6074c34a86f685b7279c3818aad0aea1dc416d944111fe254c6318d9485b7279c3818aad08a2366c6bc8a4d05b5103633d8a20875743946534273883609ae10a82450fea1dc42ed85c9030606d439583fb082a10641d5870315162a4c38385a10ae209ac2a58a8f0e5e5044139890311fe22bc2d385a9128e254c33c891b0e921e7c54b86990c4a19bc36b426b83062a2c12283ab042a1c0c5498a510e6215c42d087f50ee20fec05e8943128a245c49e86a1260209ac54b43ab82a2278a122c1b503062acc20d8a9c82a3068c2ed85c9030606d43958215004e005420c83ab02a2167c20683d3048a2a4c54593b5109a04f429d8a8e881b06d42064151836a05443b8840d848a2a721d5c3ab0b0215f455943ab953a15fc5454151882e106420683ab0fce05442b1440d882e10643ef85a90ac50eae1d58151296d09160d181b5149505460d185db0b92060c0da872b042a008c00a8415082e03440a88323149a09144c889a1131a1c1c2d393d108f212149584245836a0c8c52685a7018615b40c485db0b92060c0da872b042a105c852866f0b560914a8a885712b6103455987f51afd103620b90a50cde105420c889d155212f49e884f921cd05462b681890bb617240c181b50e560854013801d0046005420a8a9d1516262c3fa83d30e0e1e841048959157a05444a389b50a762a3c2d380f70e5e4a5421f87488757068c2ed85c9030606d43958215003a008c00a841901a2103424a8a9d1516262c2bf87070756554c9f64495804600540d180d10b92175c20b86951a8110360d18415083207e429a81fd036a15b42ac87f30d32292c0da821503062a745458a8f0fea1c1c2d1866c848b0f1c1e584131469)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf345ca471f8e6a32b2389c71f0e26177a3a5c20f0ffa47822eec6e90bd61e6432a870f1272247c445888e89b7040427d84da89a717c427f84870f2e207c9dd41658036134c2ee899f07de05922eec4d3004a0bcc17e801b0e962852269c5dd004a134c17982fd070e2852269c01b09a60fb40b244d38f1225ec4c984d2927b11749879348916b15e445a48e789c64c3c6fc48b7916e239c6d1416582ca25ea498c0672b8124be3fb81d69233216c0eb4907816619ac15549039c9611b433387ca91cb1fe433d83d72991238612691be916b062c9dc964d2ca11aa616280f500621aa4985483181be051c03b83eb106122be30b82870c8d186630c9432802b005459b48a7802a313a44ec0151a5d21fe00a94b890f700545ef4639802a18e2232c01508c91df600a877c8e33005438c4199802a06623ebc0150fad048600a812090f30054a0f485b802a521a42cc01526b9215e00a93628e6f005439b4851802a534a2dcc0150b71213600a90d69093005459a4845802a571a415c01526e5204600a93c490030054a7147f7802a52623ecc015269d1f1600a940a8f4700549f947a1802a4daa3cfc01512c51dce00a8800847f005411f4155802a0552014c0150051177e00a85de8edf1dbc15894628edf460c15a9092829b005420395d9029a535a3b5c7970d051d5637495328e970fbc51447498fd21b7a39cc1fd0fe5069e27981a68c3b12e430e47038ef2361a0afc03f02bd1b5e01f82308d431bf459f469f806e2dda34bc5f1172d19e62fa882a8cdb132c85a45dd93e600922edc0a7299d02260448e988bb3022471745d781123e122e8c0891f05172e0448eea8adf022479344d581123c2a25ec0891d85124e0448e6487e302247c442ff81123da214ac0891efd090e0448f8c845b02247a9409d802a0b5c012940480430ff4b18401b804a08b4010801b0486027417883f10925008600d8243013a109404e82430bb200842359293052a0094114822b143228745118451240a0b648ed429585fe172c14a822d0036124e04e8243004a00842ec94390996299425c846b14d24a4c53a947d11c2238c2b788f714da14fc2a0853714fe26c4b248a70884b132ca1c42ff852a08b44c283c912f508b6116822b013a4fdc4c182950b96295a00dc243013a0fc400d4295813a0fc4121401b852a0bfc212838d0036089c11480131a7910964fe801b044e08a400995210c010bfe01282ff004a0bf44cc42958ed22532121c243052a10944e64243845a08ac04e93f7052a090c24989dc84870a544b8822d045602749fb89d9004a08a41ba8389070e50744ea89a30486272214ac295045a08ac04e93f70042004c9d2897b097a135214ad3a50529172e17e80248b23086c2d94295804a0bf414a449b900a51ba14ac22d045602749fb8a570042004c06782951429090e121807509360e7c803449b804a08a4115824300ea4012212cb3908490a561e7842482cb009417882f313090276012816509360a5404e822b13261644906449b893605949d2802505e2295a2c8c22b044e059404e8025052a0b1c8be449b893608b411583bd03262ce224dc09d084a059204ec49b02ca4e94116822b07ae0f6c04e8d9313b9126e0b28025274a0bc45404165a74a08b411585d11452059424d83d9077a064c4e64165945217442c885dd0b9617642e98165071a26a20b2c37714220e3c51387f9044e083c4b08165116917469d28a148b93022479f4591a74a2854af680248937126c50a45598072550226ac0cf0849134e11380210456004c4e544bd930a260c1e5897089370f345094493892627341e58a1289270f241ea89d885832f9c2a2409d942a2a041e88a56804b0b04114822b2a3e52d49bb82e50926009404e82270b362254aee88e4813b07d43f194cc804b0b04114802118820b04a8f8229296a08ac9bb82e503ea1f8ca6682c12a3e08a4a5a822b26ee0b9406d87ed125e124c04e81fb0fd215b4116822b078a009400d802100262a144f08a5b13122a5452785a50312082424d8a8d0a7214ec54c842b1369126e116822b078a296c1fd8a890bba009428e814927ae216c2b5890712ce2a4204ec6990036089c2e58229002614fc2a08537093602143008291140a28044ba809d13ed124e2e582c1045252d411593772a3e177480784931672134c25e90a489a7172c2ec8690897b0b0411494b504564ddca8f87e305ca07d42d394cc89271334a1c88952bba4292160ca0d058228cc184897e892342bc158909488ab33848d04425844e08ac20b8419a11a0ad48be441785620b1485344158ef21f22206c52d08710b0650684150716099c1c489ad081a006c11380130582106420b897e88330b04206822904560ac413491ce85830e244d6840d07de0fb452382c113a110362068a2f141a0f441e78a4707e2274220bc08300ea3fd2160c2c10b0228da160c2c1082b0e1c4fa42c185820dd451542c1881a28bc52187f5040e2834160807b29090b063b881891086211444f8851127a51a40db82c10f451036116822b07c20ef40f889df077d0fae21187d882cb1cc40a288471132251c0b296650e96047449843e38c2e0a1c9f043258a4e3aea17ac3c1077a19a4a1a42dba6f65574a8642bd8eaa1d743f942518152513210ac2b704a107a636586d32a0506d60fa81fb0b36) (ReplayFast.packedGroup 6 0x1ab420b8661058a0b0c203801b13a217dc36786170bbe540c37c90cd218a1a543c4879f26661cf41f18fc3006209d46c143858bee198430b86d107c60a1c4c58649055a0e149c249d185860b148648277033609ac35684170cc2101c00d89d10f12200c1c189cb219a281412b87c50df236148624a0584d61a2c401819b0d5a0b141618407003650ec7e18443217e3aec31089bd28fe1f124e5c68b100607a43d389ca93a30b0c16290c913e6066c16182c5082e19844e8825504ae17a413b843f217e554caa78ebb20f6431428e95e70d2a219c2fe88e9132e4332347c68f080e0b8430b8a04941309dc13a903a940f496c2209034940b190c4f5c7370ee509ae4f5841717e61a4c06a877b0b365654402826a93d7105c3308f1d13d5280e05f82ea93d70b0c16290c90336280ca5a84170cc22744148843f13d642fc9b093532c5a25143474a03882e0b14161819b080e0b8450190c90bee1bcc30b931494074e940cd89d104ae0b14161843f089242fc7e18ebb2b62553c9f589f98a6e36324e8c2c505861124a1d8fc290031ecca81441785620b0c0cd93e3082e4ddcae69203087e57cc368843d06e5105e16182b103364f8c2668373088a57cc223843d202650fc901419b882e27e450188010802203c502961f13a222b4a1a80a70b8a19a43b2838703352816501880128ee07c440789f9003617dc36489d10cc20aa44fbd47b0bbe184c4efcea70d292746501880128f2105c06a84189003277c1658801082e27e4b0f82b3231250d42e685c5115a3b4c33487650c920a3c80080a7054e280c2e68441088e46bc4e891ba93bf105c4fc88012c3e468415b917d286a17342e288ad1d7219a43b28649051e3fd405382a7140617342208447232a46644e8c6d513ee4dba400ca0313f2105c368880129ba0dcc4ef82b3110e27421e1c01b0785277e20b880129ba27e450186d106e6277c2238ff493bf221c4fc4801940627e420b841913be20046404a03940a27c45014a0593f2105cb0f8a0705660b2c8c48ed31409281e20b961f13f23ae48d082b722fa281645694350b9a17143349314940727e4645828f082e17dc50382b3140653747f88441140a45fa503c9f90bee322c14784171fea11048ca8a058c2a1c82501c41713f217dc721841893f3105c4fc8a03140a0b2c74f4a05882e279c501c41713f2587c50182b3059613748c44a03882e27e4b0f91a1056e13748be4a0185660b2c8c440158b8617342e7801517fd123e8cb848f232927f6222909293f714bc21a441988320acc164908a93f3105c4fc80b729ba048c4fd89e70566461c2248ff093f757a4361817b82f658fa4fcc41713f627e44fe82c913ff11247de49fd882e11247fa49f9882e27e420b8eb9211a0ad48be94db015602bc4e449fba33e0b2484b49f985660b2484589e929b5273e5a782f11665105e20b82c5058e0ac416189cf241a3d2486588ad286a029c2e685c50cd20a9c3b286490c860a3c81e85cd088e49c436a936f0882498c4fbc52d08720034b1549cfa74a105c15882c3190257e414782851002273c80948018d92536c3308bf7015e271220bc417058e0ac41618801241a4a044fac0a7089257a481e480185620b0ca6e920b087e1124901901300be20024f9c4491f85105e16182c5058e432c20b94db13d643224f8c387167927ae22489ea93df0ddc76d49ed85860b148648445218527ae7e189e983021b0a4f3cff50892467a4f2c4452331278e21f919493c317dc72149df8c2e006ca6d86610bee005c05782a90bbe4bcc3bf83c093bb430485f848f2185276e3578539297d27668cc8445233d275e21e9194939f57e4368844706e52006158841700823c0c4e743c390020f0a4eac65d2629274e2fb958d0c8527462238ff0939f02140be816f139b028c06949cba7be177a47ec01b0fd202ec3d18cb111f927265f186c3138f05bc10149c5803618dc2fb86cf28f6177a4e1c85b0405130e8429119225e44448a1915f22c6453c02b84c2937f2eac5d48bb30b622eda4ddc7af2bbd26e601a883f105a583a4dac6532b5926ce16382b7230926c62f995e6935f17bc2f9916c935b203436e49a9806e308a0f0c65303c1130e01b84c288df1584333846e934f157c39c49a587760ab243ec65510f9268e3be856883371924ace95df08060aba0a8c40302a21fca0cbc19b032e00a24d0c23d0d29054e0a9811a933f1014989499d9d9230024cdc6152a45266613a827720e108de2fa94a08257141401d85f3046e04ac25688670fea23a416d89978dce136a4cac61b1ac23fba4c9c1bd040526464c884f309fe45824c8cf2b22cd262e30b83e30d9e20042ef873d0fe51e36200836f06da1e34624456788d611a433385668de717dc3cf938a8de31cac4c586f10de61b344c6c6d50fe5262e6ce872a931341442448fc68fbb1be43ee4987926210da4c2c6610552241ca18498380ba0a1ca1e4981918e248c6a2497f8bce53ea4bec01f055925ee46388e91d0925de30b864692eb1da4ab849738be63d0a4b8d4a128b2093a4b7c5e7007a107a454d335007a22a24b3c24f0bea5164a504963802e021a4b0c5d50b8e1a424acc3f303b1254e0068e26929b13b437a87750f91251620188050ef61862418c20d1061207e1078311179e0514120862515ea589239acec51726)) (q (ReplayFast.packedGroup 6 0x1a3e3478309061a35ea17ac0a705ea0a9a43cc0b11c291e7e9fb810b13411b9675a86948b73404c15a8fc289b71d1462a447b8fbe0f0222ac0f701ea40d20eac01b03f607d442881d4882709e4006800f06720e2c1ba80bf04c64f0c403885508264d845c5441986120c140608c088753187c53343738036200c2dc86d8864b536c33082a9002e02bc34a88fd0d12536c1548017015e3a9c82d861f04c90b0e161830905e634e41ed8c288587227420c41b5836a0c2c1d441b595ae0c345eb419ba02e11d480d414d98aa177a067c9cf06120bcc695408da43211d49114083871e02fa032c08d058606d422a80a701060b2c03295e91fe901960cd808d058606d422a80a700ca020c16580cf296a11048ca8615086622cc29c8a02819f57a44f34083858606d422a80a7011a58240cd808d058606d422a80a706e6019404194b5088246bc30a93d31166548c00686b10b5e539c0674083abd23a7a032c2c306e606d422a80a7011a066c203801b05be0b8403286e509b6468401e814d0c2e020c7fa8441232a0c94a918be12b9a466c8cb848d09f611dc9dd88bd118e11ec8ce897f01a9053604682c3036a115426d819b05c20b7c00d814d13cd136e0da819b080e0b0c22a82df00ca1b941708373014e023400d82cb0f3e185c0419001088246bc1928ebb238214b427d84db0daa1fcc06a86692afa064ca3d83b70bbe17e41ae479f811a06d4161845503360b8416f801b1d3e0536020805d177e05f40a64373858606d422a80a72bd20dca247c01910f10f8eace82ac86e706d4046837305960f8c7fa4373a002111c8dd41b5858602340cd8373296a585c8da879f091e034c06a86d126ee4c7c006804717e606d463087d08f3f066c1b982c30036275c2fb879f0d5a1b3c9bb931f0cc227445f9479f93ae17dc1b9819b13c21bce1ee82e68a4707ec0fa81d886e70b0c1b9819b0a46035435695d901a6011c379879f27f11bce161837301aa1b4c0cd86ad00362fcc0c9947b0de63a9c30f87c48de70dcc161819b080e1ab436980d52bb2034c02382df17e6006c330898b06ba0edc3f9819328f63cf41b4800d04c60e3c3a282170a62539a291c2c306e6066c29195d9091f1a4c26680d301aa085c2cd93e301de011c6bb94e717e50dce161819b06e6123c3568416891f0dcc161819b0a46105a1b9c19b0586275c2fb86170de61b3c06a897b01de0b7c4599583091e0dca379c9d70c2e17dc0cd84070a461bcc98a49d7811a57c422284471ffd25fe0e581c304050e161c28303060a106222ac08d14021152247c08d091e0acc8c08ff122fe11c407c8ef0891f3fd48cb848f01f211c45af497b8d5a006c9fc88a717e6064ca3d482b90560f5c1ea8c5e913b0f5c628482b9b220f6c61f46e5811a444c16591068d1f2d9c1858b4e80cb029c032944c88332bb41ed8b5c882f5764af44385ac2a0f541eb8c1085870234b0f84190cc2105c2fb959905850c46a8186fb06b90b0e04682c30592424c18884471f790c4604682c30592424c20b961f0832066c203801b06221ab41c2868e8623006c188868fa96a50fc21e908e882f0b0c164808d212e27fc20b808d05860b2484b961f083219840cd843f211e017c6a391b90a5a53bca5a8bf726a6277c26644dba74a27e220bc08d05860b244fe909685870234b0f84190cc2136c2fb9599011a136c0cd82c3296a466434784171fe91a3ea1f89d689b702344f3808d233e10fc8ca805f03360b0ca5a84350a3a023426d84192c3e0f7c8cb919f211a19842f395530a4e441c8cd810109f653ec45e88e912f6265c8ce87092345136e04689d88587023420c961f0336101c00d82e105860c441c28ff50da2105e04683e3888e4662188c5f70cc21a3a161c08d233e278c046919f058601a43108ebb0a3a279c046961f0832198400d83110bbe1b8c1ef9197211a554caa79107233625fc9df84da8623023420c961f07be42342fe91a322ea554caa7910723363eac93e9334858702344f2426b87061a52046c3e3058e0b0c158826b241a0b14865819b062252d426e903d0882111c93192710c2a10dca9188b3001a1ac404685af29cd0c46053840700360b7c1708083207a541430b80a70bea110493183252a4649dc9a2913709f60404372408380820a1c02e94d70622020a1f1c2c304d60b1c94082b1241a0b144fa90ca8623084c0a64065814e4d140e2806510550a8e1888b4484d7066c00d84170cc209ac35682a317e60f8c2fb86cf113a4c7c4e8c1fb13ed227636785f717e61ab4330801b0c2e177ca3d819301a90f8e20b82a304d6066c1f1889d01aa58ac02389d08e1317f438449d1a63e1e7e0fd879e931717f44e58694913b105c0cd82df05860a8c05383e32bd2282413584070036009c4e28621131607a444e49c5a4c21124818498b804e17d406a962b0346011c4e28449250644d44c59260938b009c2fa8fdd207e40c44c5c505265a0c9408092748f3f085cad143e3882e0a8c16184dd23150a8e0cd826b0d5a105c33082c50586006c1f19585263e52d484e82a303f607d413494770f3e17dc36786d1138a51ec2ef86130c2a077ca2289dd160e0c2464e479f85860b141f1819b04d64c7c0fd94b5082e1984ac286ad219227b4369947b13e6006c3cf87c5128a58da3cfc69526a658da1f1c19b04d6) (q (ReplayFast.packedGroup 6 0xe3c14882df01061ab4203880d0ffe1b7c2a285af0a62080a4fbc7af076657d24fac6f90a350ade00e82b70d1d0cce19983c50f06177a4f9d0db08823f4a4f6c5cd05c1279622492e093bb45a42248fea939f42142248fba938f0124b1549bd89f614148794995a11213e484048d188f2454244ed08708ee41f2041c0650692020a208d4df1e690c2e208830906162e3242ad121056a42123cfc619086d1d063a08fe90882450a3a0c449087e3f7a389d14108823f9a20bc5ff1c85104e3a0873d0bbd020e1c38082866333441984083871e020a151c6670fe5020e041841329f20a8c14194b5088a13348814413817e105c151c38f054510465ae830d1b3d0b862ea8744857b1c4c32e82bc81070e3c1708283017e0194041862085c301941708395017e0e4c20784110522095412984070dca0a9c16f82030d261ebc1f287f30a62104a170c29104aa0a8c203806505c21e7a372d3e32b9a1b923cfc6930f5e021a170c2e10d6e570c372c7d105620072151c29104a609044ae82a3071a06d2151c2a305961134a7e814516b2226c42594908c432fdc17345b98cc2177a209c40705be0a9c9b08203070b007c0ad4373a30e0ad484b42cb96860c346a542a380ca0f1c184830b05450b26101854515b6056c089851a854f0ec4057936083ab01941e383090616207c5a240bb8f5e1eec3f940878eb21d9c3f9408387d21a4a032c0650106075404380bb0bf64e5c9c8800f19b2206c15582a70cd2567420187648177021c0ea8083017632041d182b3871602fa05dc373010f07540328083010e17eca9493972722003405d94b527a60acc4e7889c8567019404180870bf64e440ea80bb272e0034a5a93d32a520b2c16488d11fa102ee2fd8324810f006c03280830566021c20981d513e6006c03280830566021ca5a84132722170c05d82eb1166009a159c41303aa019474789f300ca3a3c15986ad0b710ace209808305660e14013441380ca020c00d84130c42021e02280d9017621fc00c80868c43104ca5a82cb03aa0194041879f0d1e4e442e180bb11660baa209c0651d1e104c0ea86ad00ca1e7c2dcc0491809104e0328e8f05660b2c0ea80830d1e0e161ba93048567020c6c441d580ca020ca0c827923f2003c15981d529b6279436885b90106019415989e50da209e40ea800f29b647e4a0c89c686e7020c17d41d5856601940418279001a47e420986d106e607541c294b527a611ee5038447087a40c21c2c5ff06490dce23d837527fd075604180650bfe0acc20990e328320ce40ea8325a7ea0dec9ff42b380ca020c13c800f23f250641c294db064a0acc1648372870b2794032808304f2003c006838508f651dc19c837503ea098c9fc936110aa3cf21c2c9e50d5a01940418279001e00342ff91f900360ce41c2802723161b4c31082e7263e2fdc33081fb0dc9188620383a9132a0e8431087f326c21dfc453438580ca020c4f283390d5a50644de81d585ce4c7c5fb81fb03aa3ad41c249bd80ca020c4f28279001a50641d489bd070a27b40ea866127f126f64f286ad080e01940418279001e47e4a0c85ff10063a9c3f99361137a27724f6c0650bfe1a524f2c08305f6104e0328083106a104c23d49d78a5a1d124e8c8590f95273e2209263059a42fa2dcc5b91c26111c15a90c2938f0acc1648fbf088e42b247ec3872bf1020e032828b01050bce05580f08107019414480828283310c1e78d58814b2f8c4e34083814a23f40528083139e0c94a6d80af139e020c03294db002e050401391b9070e0bcc9a0414180ca020c33082a9028208f400d838706724d041e087df0241273e052808305660b241b994db015e020c1c3934100ca08f400d8661055205043d182f291fb27cc3cfc2cb05922792192c5b908920c921b9cfbf089242c2192d0c9056a482a179c23d064a2fdc330869506723ad2161c7e50fe21b62052c0a505120192052c0a50586019411d962b11fa442c22489d0814b01941448083070e4d0416180650476009c8c586cb01aa034c00b80a505e60dcc05194952a463cf469895b286e7085c06a42f39c4611247a342f1a41610fc90142c38106019411d823d00360e1c9a082f306e60b0c1788cc70e321f7cb158dd885e70194144879e85e30bcc4e782f107922cba3cfc0650476275c0418387019e0354ada94dd05660d3c1a88339071a1e7c0dc81a3083627b491391ff203a4484a2880770f120f5c4e749ed8892169c0cd49d781060e1c9a086db0566020c03294dd051240624e2cf1f02511a3e8c68449087e412a00ec68f003a4052347c43f0882407213fc6950eea177a041c083138a278c032827f13ae020c1c382eb05ce02aca5a89c5099a1a3c62090a493af006c041823b1eaa21fa13fc9c513ae019413f89ed13e7227488582cd089243224f6c065138a275c16582c904fe27924f3c44921f5279687d84491fa1278e40686d893af275c03249c5938a006c032823d01060bac17381fb17ee08ec43f832d0cc21b924efc02713bb0acc1648496938b09f40324027804e27124ecc4b32b9a410a4ebc23b0106301223dc339071602fc17582e717fa07ec23d8bf693a30adc90549cf968e0f445ae498b8f921f9c311823e92f73154698869485e70c241798d2507a234e247ed03d056e404a44ed03d059a3f0a22ac4552185) (ReplayFast.packedGroup 6 0x5ac06b481b98aa1a42163c5f7297e4f0c3dd87af285d0ac665082b1058e488490b4783a28a11047f546398efe1e0c31c423d88061fcc9b7823c8e77417416386be895712aca3f46e5888226442209171058e4362052c0a5087a1dba166c80d0a8602fc36f4083859a020ca1d43b1816e1b0c1b99543012d020e16682c301050dce0208c2b0d8624ca199cf9f08ea3dc2162cf5908ea3d3a161c9e92bd10616401873b0fe5020e37282cd0106019419982c3058a08644f186a7030a206c64183b113910cce37282cd01060194162897106661b7c3f288ad0ede11141b943338dca0b3404180650fe21a9c62b833329b60a9c42a4971859a0b140328083056a22b419982cd00be019415a86e50da6132c50348ada9b60a9c330885599062722162c28905990ad6aa482c505620ad409142c59d660b147274827870a167a372c08311f915263348a088987558428d43858f0a34d2199c373087e029605282b1058a42a206bc0a301ad0b36032834909860ccc36d80830a92202436c86a7059a1e441c291b8859b020c26183330db622b440d82cd002e46e22a4c4c30666103e05f89e2870b003400b82ab1aa10cce0418065104e32041f78827010632041c5833286e3005c1c2433380ca0d340328083104e3204261880f017e0dc479e834928c2100488483750696035412f8a7906e618042f283330892215428289cf22120354032834b066e1a541b085a712aa1b944b843719e7a103c20082a70cc2391c6418a0906e2171c10185490fe50dc61538c831412080c1b887f2941707040519557181d1cee30c84390e761f12504c3b3055127c637c93d686e70dcc15882c52161209e0328349010601944f883771db6209c032953d00ca020c06a8f3d039207044f8824106ee0a64aea4a078f3e321421b49f186920a423a4c7df0e91130e261808313e1275e1a48218939f17544eb8c5490ab21544e782b51fb1281649884389407003461592e693fb4b9c12e4991858a4d5242ac44910a9209e3e882c51401130e0419340861b4f7caea42b7904e0b1c8d342b39c6e07d464185cd2ba9020e041943b056601941f782b713210ace15982b7861a4f8c9bb95cd01060adc2619419003a0ad450044c3861a130a199c333058a0ad41b980a508863fc2159c30d13221a4c15b82b305cd0ade18693e32b9a0ada4fbc68910061a2c3d784130fe5236e03289f7100e1ebc20382e705d2018446d49f7a78630d4ac9448f80c2098a186c30d010650ea20cc017091d0c364fb838913ee27f420c808307160c32500cfc508923b82186c0bf074605844ff94f9262e18c4315830d00ee2c3a3c6c40f0f1927f64fb89f981aa0fb403249f7932210646b4499181063622166d4f9262e0b342219555058e423a166c2cd0d1d0c36567830d174d1db635682d7004a101c40487370fe510660328661010610641f487bb0f5e0fbc9b080171b120b5c01284070d5a1a2c3b6958488331a4c1778f3d0d2601941538083083226441f3821326c2039c4cf95889323106433086950b8e1a4c35680651e7a101c1fa83b313ee1b4c3f985430a7621361bc8744883319840328f3d0d260a9c20c83e726c256140738083080e085c43a82028833020c045806507ea0ecc34986ad080e27dc36987f30cc21a542ff80830832264430044198d2627dc03283f50cde020c1e3884d09961b8420c8309159a1fe45728b05018e2eec58685a72861106606a8c9b160630245d18581083201dc2d38fcc93ef1a4c4d9c6ad296126461b780870735236e9ef8262909b328c1848b128edb1fcc9ef841304c51b9615882c5215611d485740a5a11e0ad48bf408381060bbc04180a51ad1125e28089b30237141496f40a5810602949bb825304ae51ac08d433f8a02264211dc9910a0a4fb208dc083014a4ddc12b93f900c2039c0ff81fb0d5a0b5c012840700ca0cdc11d88030f8a0fcc06a86f90696046c04e884d00990cce24b82b106e6236c7de423b80ca020c05293f90666039c0fa81fb05ae00941fa88510dca08ec356880d0dbe034c5c04333810602949fc81fb066650543ef83c5066e0192199c083014a4ddc129825728d6020c052937704ae4fe403080e703f60b5c01280650dca17fc19f833310991b9604180a509871b949bb44ab8cba08f63bf85de814b020c11e8803282a19842038065054e27dc255958525fe4d8412a80a526c2003c04244ab80ca0fa411e448f801a123a11ec0830d5a08f41d189f700ca0f84330837d095656121d7d47f0e7e177a11ec3af010608f47238d68875f020c6b4838d071e27dc041806506ee0ebc35686c3299e19842038f3d0d2a171ca5886d30fe614dc3a244ab84ae51aa1d7c38d071e01944fb86c326c20ebca6786610d2a171c2fe8f3d00ca0f9c1bb80830d5a2d4c361840705060d2ca5a8c412c5a52c436987f30e8a01941e385290b4e12ac4fc84c3058a56ec3b68d1f13fa2d823b6cb9918ba30fc40f8c2c89872804501843f0986470c3b691ca940746a48d28e5b23552806847843f212d27de4fb89ff869201924fbc0831ad227dc03283e717e60d2c15380830d5a203410b8b810dbd27f61848d7493f3443c4c882c5137927de0418d6900ca0a9c1a6838d071e0a4416f825504a6020c356840713ee203436f82c98b5e169c29b82c893ef01944fb82a7071a)))) (q (q (ReplayFast.packedGroup 6 0x45419a433186a6025a163c785058d0ca64838ec91df106660cc965e86170ed41fa819527550c2625d85b0860b540c3954303807a41d2165c73f0c450b1e2b4856b0a0e4f5a0a8c73702a10ade19581528237140408d42b587ea0ca41e242b1a1da46ec1679270854b424c16890c2848f170c2e7872a847b0fd419b838482ff19a4154415b82b605fc61783d1188d086e02a805323b1086633487f283ab24c44fd820283730ce45f341b5886610d42e18eae831b184c3a2417f87920f5c61d416b8e6a2e720adc3d507b60f3c6ae40a58a4e13ba04cc7af0cba1a52041c24105320994642867680cb019404180990bee02940b58b3d106a19140ad837f07ba236a0b5c083014a02640b5806508020e54163416b82b6029404180990bee4d0414286f282b7026404189e1014b056c03280a50106100404c86cf0ed224ca0adc3870149033e0a2957929f90296032834b014a033c04c80830bee01940ad817f26ee0e449fa415b871a0296067816b0132020c368806502b605fc9f19547069202920bfc6c90bee19840bf83b30c4206341bd93f482ff101c36785f70eda577c9fd415b819e05ac04c80830da2056c0bf93e32a8e02920bfc0830c6e1904067840701321b2436786d10bee059403286610bbe05fc0da898d0a8a16cc0f9951282ff101c36486cf0da217dcaa380ef295e12aca10415b810618dc06780990d921b3c36885f702ca01941408621263e4ddc15281f50bbe06d42d940cf82d6026403281b902b6020c04c8065019e175436786d10bee086cae485b282c717dc34a40cf82fe020c640863702d6026436786d10bee05942ef80cf0cbe31544ff80a502c614b4357417f82b6026403282a70cc2320c693415b810605ac04c86d10bee01940ad835502fe07543b780cf0902121424841d5a8ca0fa4723417f8f8614540e8854f06820fd4a6d882682b705fc0ad816b013201940dcc349056905fe640828f0105056e64080830c82026436486cf0da20594032815b036a26342a2946702fd06d62ea85f72b9105fe158947e82b7056c64080830c6e02642fb816500ca177c067865f0692058e0b5809901061b443b78471088e12147e3415b9902020c320863701321b2436785f702ca0194aa482a70cc2536ca328c830a92177c00b801f047a540c37c947f0e7a15140ad82030b56146a073c6130c2e039c0b1416b8106026436886cf00ca24b42d981c901a9039e2ed93768133020c073809902d620d41cb864a82d702641c480830ed227fc0bf8219013206040738c81080e020c032959d036a349c077954702d505fe04c817f01ce3204203808300ca06e450183792a4906e60738083170e0264640840700ca4ddc2ed880d0a761ffcaef884c836b02bc8fd409981061da407380830c9606d41778098831b0ab4ac286172b110266041876900ca039c04c89ff0106022c98b81b51b121ab40c684070c4a0f1c03b807b189a2c0c4bc872f161605ac1d8954709964db20dac1b50ed2020a0dac09900ca275c04180e719020194ace96528133020c3b4808301ce192c9f880e700ca0d3405f8c812bb2550c0c68d890106022c9c98625036a4f8c15b833100ee01ec6268b03160e1ff404c8b0b101a14dc36e8b090b4e125a0dad59d132255f20c6c18d06120c145d1418d95ae0c0c56740e781061da41c680e713fe063405f8083050a0bac07594b527a60a3c0b540e7870e06340418285296a039c266818d017e020c14282e700ca039c405957d05d603aca5a93d3036a2574203837303721cec041862500ca0ddc1f481d506160b2c3fa932516a212fc5ac41b985020124b1582e6831b23f4073c083051e039a07dc5051151039e1c680830516190431b863d03720a140739317101a4da426595470dc9039e20380bf101a01949bb931f01ce533c3f9872d26d2132c370829301b612e41778165016e0354aa1892d1eaa34b42a6874308261cf42a284ef054a146c38280fb0106189403283c715c21d344a1889f031a0c245ea94431785063656e944315a903ee041862500ca0f1c0c6830900ee083407d8833108e251ca48874d192106361238b5b17122e0c5a583f9041e1684a21818d10b9091e4bc874d16a2091c5aa454d901a4da406a8065125a4ddc98f80e7299e132c3708d2d2a86101c05f87f30e5a0bbc1a683e707e656142ea87450a6e14a42a68ae111ca0c245ea8bdb276a2db2472cad915c64ed456e454d81061894472830900ee471c6a48d8f0a9a3642472c9bb16b62dec5c48b8f16d2083c2bd88e4937701940418625078e25e45a78b5113c62d724c6d50313e90ec604186e5088e14b44c69102837327fc0dc8219120e0e1c37b80ce837306e40328083076205bc06a81cd03920104a9480b7012e27321d8d529076106e64fc81b88a9b1fd499241b9871a06e2158c63d0c6e1f9c42c823d07e906e604189cf0daa19042a680b70c7a18dc03281b913fe26ec15b80770996169c06a80cf039a025c4f48913056127a606a80bf0106189403283c70fe61cb44bc8b5113c60fcc5ae49e38106189403283c712f21fd404c8b550a6e487a4e7c0830c8202fc4d649bb80ca54ec4c8c3e701a919165b187bb1b1210043224971815e0ab2322cb6313761912499c5f72b3a19244dd8694915b40b4220923890ab17c42fa85ed239905ae372931681af) (q (ReplayFast.packedGroup 6 0x29ec220923095030b9476d4a7fa56e10fc9444a7ba08210fc829439797ce0e5a261c537098529e69328441207d298e5318445088e41c2172d3e305c929dea1080eb01de10d24ecce0313b1170e8ab84491fc50b9617295cd0b86591253ac537297529c6145919094bf1e9c3d9942e80fb416487491eb236e014c03e49999332472c13d900284e309c413d90108987130ca188a5e94df09ec13b8ffc94db43a407a9058855f169c11d41db83b64f2c1574a6ba7c6380c3e74a69806600f47ea44eb89d622041ae41bf837e294a533c4751ff127be4f78fee92ab09dc13d895485cb4f8cae686ff27ba0b92129c2530521027604e82e894cb02b470a425d9fde09748378061096d298e967844920bd12d625a80e90c7d008e3f1802294c304445c24a5f9e1e0d720ddc7e1037529768058ef894b710bc16541c7a48211e485e41bf838e06fc1014a599df2296470a46138c2634c252cd4930a9d02d605a815485830b041cd4a57847e1f2250dc527143517ce9f7857f0892458c0d590f481930c84418409394021f444ca801d012617cc06448818df24f6a2bfd039089249ea2bed061205240e480d888120a115ee2bd857f0afa32a22bdcc110af6302a37ed2dd09f24b4a122c24524fd09367648c01077e0ef437e824c94ab43d423c92b690234b0c27c92ca85db006c19783bd10220bb2529c00d2b3d267619d899d0475157608b855c8b3f3b242cf476f86ba146c3b784c294a300e48494a4f8cbe597a526c379011526764ce9560949711e424592bc8ccf199c9c44a49838a27324ded10d0a0a13e48af4995a3ca58e24bec0af13490ede33483b712fa2e121b9c41b0f890cb64de8994858f0dcc6aa8c3c833f3b2495386e1033e155c19682c6948f195432992048f571eac2db4a45aac21e146004a43899610ca520c94f1901261e4988203130e03a4014445588aa03dc07c8fc2947f200c4e843d7a8f60f5a21ec43d088e3fda51ec0a3289928ee6728bb1183633ec6368cf4947314b45044a378d1e122c500431f886610d42e6831e946b14e421a4a33987e362c2bc8d9081db067421c801701da18fc25949d182ca2742478c06511e128c62948d3e945f01947fd4a2d901a002c36e4a2b887a3f7a514c2a326fd257e293895e944f10f482649478166251a511c79d16250866aa582192af92886056846c943f02b41014a1d9832030c58d43d1809256d21e4c3c917b60f445e1472383f601aa38ac7150e46177a50dc6f909cd2866a818b7c929f1ab44234735929e08d20b5c73502d62f6c1e58bca937330e44dc4a158c5e3462509c7991a1d030606080c7018a2bc2060cc4b01822d82508c6770405283eaef85de87af51c42ef43c987ae0f245e54a098fe618643a242ed83f60bb2501c111066927fe973943c937328246ad83d31b41229e859928086470c8c4538d9107a6355a4b5ca0308711d360d689b88c3b18744b54323914e0f641e58d6685630c8c4ff874c854b0ac415282d305aa4662415c82b141b343c67483d9183d282661c8c4494074eb430c49ff891245e23d5c7ab2bbd27ee0e481c10405050661b8141231d0cfe6c4931f190108ee19f823a91a31decaef489d913a122c4684677934e19da331c46d0547198c151491391be244a274c55109d127e621e914293eb0b6423947738ee602ec00d48e580ca23924f4c5991a65278e39383af0a892786b1e90490a024b724ebc49d1dea58b24a3cc41128d273e2ab8e029227244c3f949bba7c64f243e7499185ae241a181c0390605258e02f955a928f380c2ab94e891cb2c74638831319ed236e64a8c9f079a32ba454cc9f195e0f6460648a79866317c1e68c3e90ff17dc32385cd1e391bb663a8c7f173e31f463586ed1805206e2fe87b3103521762ea8b7e90af01945e84831906211d423c90949063424424491b08d4b002ca308c80802b174c00a44c1898220c2079c6a501e521360b288a688e70aec23947d780361f5a03ec27500f90ace16f82b284e71ff41394847aa3e21fa3d0c06517d91dfe28294508dff05943d0431b80ca0c6a197c77f065d057e032815e822b1bfc08a48358d161a240b285de877309041dc483384264e3218bc065062d01f6018807c904f1424ab7400b80ca002a405cce918ea0c3c59041e780ca079a3e2cc1718a511c62388cea8edf3b2478042f785ee327c58482fd19111db600789628e9b0c8c955847921d10c8e240832284b3096498f473fa5461104836473d8e7a324c1ec83cb19311cf66088c0718110cbe19783be88fb11f44c4473b812e0c42261c4c306b91cde2ea8669031a1fca379c6f31f8e11dc7e846f3891611e482a42af815e0aba372c1550a4e01aa33bc1131949191662c8096864712141914623878e207a2d8c68b10061f1411f947e875f0ebc3f9456b90ae1d92184ccd5198a341467c83091a2515264068548892312445d74261a5ce09822a6c8090a93019400586de89570f2c67144978fd21f2a248cbbd079a2eb2238cc2107b23452209c12f026e00a21fcc7fd0ff234721f5c14702ce0fac4214135ab5e4d1a096c135025a00a21eac94f04710f16120825f07730a649ef4397aba20e5a1dacbe71fde152a1d9c5cd0baa1d149b743b18c3228121cbcfef2a1610ca1c8c9eb27f50dfe00d81db03ba010c42d437387920f5461841158772) (ReplayFast.packedGroup 6 0x169c2d68291069217fc3ee42b3ac9623e46c442ad93be1d0450080270356307a14dc9950a0a1d02131ca011e7229fa12fc95513c2295442f425bab0e11ba12cc7c5004e29544dc86310e7907ce12f8c850789076e1ae8311066a0f5c9e68f3c833716e430f8a928287300c5cf8afb18e631dc06184c0827b357c601413786ba0da4195894e82630dbc12f402b8056011cb15834b1492558c06980d52b6a05a409c81310da61b2c0ff93f9221204dc1bd853906e104de0ff81f30a8a0ccc0498aa2826307fc26686932b1e008c3b0402b80560d2cb2585a7069616b409887c90cba06ec01181370b5e00ac1a78377099a563c09dc29127c62a0413295d500c2158209bc5ad0b4e16bc0bc833b06961984a76813100461f2454a877b12e20ab400b854f01560b24101836d153d04c6015869281272a2c22486fc80571b2c369817906760d2c25c93a50b4e132c01587c90ef606ec20a8775106a3be40498065026e04c41c7853f0a722fac4408a8b18ea33d454d8bb4826f0ddc9d38c8082630d2c9d28179069e04741cd829104ae0904ae68131027214dc18489bf1966033c54e8ccb05fa32d2098c54527ca14d497d8027058e337452a84491515024e2d386d30f921dd441a87770ef616bc36594ed152a0ab45fb897125fe096412d82c90a9d00ae26586cb0b4e0d2c9d285af0da605e41a78f3d02861714015838f06f6021c29c853f1102024c064c48f1901024e29c84330a7e4e94a768a5304c618043c081da80571b4c36585a70996050c2e28f3d06964e942d78179069e0cec015839b012601945f580c90a8a04c409d809d19010326a248f3d0a6e1d0c5f3815914b21fccae6853527ca157ca49826114760b5c064819b08762622049c34b274a05e41cd833b29da024c2a281310276290443a836f0fb2269410140938a6e2b745f3402b8da61b2c2d384cb02861714a24834b274a0d3c0bc833b023a12e41bb8291048257340158065012604e4098813b0a6e027418489bf1966033c66b8ccb182a0f64013409380ca4e9408481a3025e04dca4984ed0125042651d802708362832015c6cb1e7a132c55295cd2892169c2d786d3056653b401585450e8a1fcc4be85af25ce0b22015c2b302124e9429b83330a9e04f49b0802b073a1e0433c8a3b05361f420a1d4491e7a0d2c9d28179069e0cec34a85b90cba042c62a8065010e0c8c1bb836f0e862fac9bb83970c021ca40a1903086473cf4a2485b900ca1a5462a93a50e8a28e429b85290646068c0978137012702745008093154603d454541db8a721d1c33c857b29264f2c0ed878714ee1b8c01387d1132a2a1446d879b092915ee5298a35004e22a42bd849495bb5734529854505be0ccc2a54323804e05ac54483230d6f01dc545429b94022954224847d20520a6c830426da96a1adc1364adba07e11249414ad98f3625ca56bc48908ea42da25dd65b0976340a56ad01d1ffe414c7f4955920e12b3e19982ae8207040c6774acd8b2e1f32565d57b19e52b267e0848b20592b1e2d387cc958b17bc8bb929e9587186421c4a55966229522b0c4b70162158439c4abf8a0a177255ed023088248a21ddd07308824aa206bc04701ad086639c83bb043108a611480690051269605789a50fe52aee16a8ff48ac315842364ab994ee29aa197c10b065d2ade220913c956b17ac342933f2669295e2438a7c942b111c222902a90bf1f44032885e93fb2a54a884761aa4612da3a8c7610ea228524f6d2cf243a4b3492185dd24dd1e063e88a01059e009a0c7cd6b066e07640c783790669158e0c393c9055a1e042b147dd8d26563c52b432f865e177a0c8c19125f227b433144ef8fba321c27743b38766177a237c3c508de27f2559d073090e41b2558d02d090e40a2557c48708ee4532556c06523b92aae00595f9080e1fca554c81f17712a9e23a8489213d2a96ac3865f1d0211aa551c065197d292606a8047149129b62b38564891f4fe424782e694b7019460982f91805037606e80e5163d05361888745029928e632e8a3918a9240e2fe830483cf079c6384723809a573c0eb87231231077e1c2836b03bd22ee43888ba81ef03dc53642f384ee09ec7ea42df85be0bca37ed2d90df9125654586fd0886125495140b5816a14d20a8c63b02a11afe3448902887b10f435f4a4d900a2d022eec2bf0bb9258e3598a5a8ccb06044b142b383f60aca171c66505c5272e1bb8a4c88df02c423745b9845616e2164c53f05910e4687183908dcb003437247378cca1cda0a8c80902a1240e11489ca8de317e4378469d8152240a34dc69b0d3a2192550ccf32a4e346a05ac1f903fe02d254fc2eb0c4207ec8df4a9d95a22c5c0678b2885b70b6c59140f781f203dc7e647d7842e1f5a163c2c7201924d6672893519ed2a6e6848b2100ea262254cc0c316412a5e00586212bf12a563308c6728c92a4e1db87f29523002c17395f8951f1ee43d68a391a61293e50f83710c7d1056402858d08290b8e1718c82943f293c50f863e951b13e48b74a8b9fe64ec2544cd9715d62d341e58af8896312cc25886b30871097698287cf04b92a1e402823f168127e699a9303088a27e2508c0112cb90cce295852914210b16199843f0589092e398814504951dce0c08772950b55dc11949e38f4e278a3b9c38f0115060e0c1877294f7))) (q (ReplayFast.packedGroup 6 0x1f244d0865f080e10044788a5518b2112470540db871a026414c824105221b0c20384012bf202642d384070802132c70a80db0c8a23c206dd55300be101c20082c511e1026601186d110fe008c046c6d1071e274a011c0230586008c0b281810b5a16bc2d3808b14221b0c1c7808d125e065404c83f313d207741bf894d0a8a0d4c0dd92848133008c0c0808b071e56fc4e58165013202340b280230302284436185af0b4e24bc0ca81fb29de022c0c9945b070e036c2d3944914ea13b41578aa281b702340b280230302284436185af0b4e24bc0fd94ef0116064ca2d8387027202d6478841b15450236011818101160e1ca77808d016a0326a5a95f8816b1334046c0230302022c1c785a70b5a12e40b286cb09960234345868913c653bc05a862107d2369a05ac1810d86022c1c3838f29de272c036816529b6050c4c583c706961ebc1d785450a36133c0328aad137e53c465981672c4a210c6658ceb11ea1c7a046c0230302022c1c795bf139605940468099869a0d4c06d408d8996008c0c0808b0d963cf4b1694490d8638541c3838f2b7e28442d394ef139602344a78621008650c453a84ed055e20ac05a80651a1a2ed440f8cce811b132c01181810d963cf4b1694490d863854a6d814d030256fc33c808b070e0e3c1338a110b4e16bc2d694ef139623c4418808d013215145678aa28133130c11e8a74811b0194119886d1256219c439891f10e2087c04c81812aa60d2c19d804f14a603242788aa715ae3c341788ad90119053602c80f082871b0cadf8a111396059402f962d0f3e281c4a295530ef206840ed413da9c25314b32413b8a4e0b2a064c8b114fe032432c895110c60b6437491d4819311e4857409994aa181c3048aa723c5008e04c80d5004617f41a98351069a059410b83991c9604ec3b185ad0b4e0e341bb81d901b607ec39387a7026e03242a2413b8132008c1a9834d01aa0e647258217274a169c4b681d917e607ec09b93f9190104de4a985fd099a1a4cac7881b07ba103425b40c98d961a241d74099804617f41a98351069a05943b185ad01920e341bb80db0e4e1c5c3d3854505221afc1dc83dd099a1a4440d8d3b147214a404c40db8b5a17f409b81e90d961cac79e80da826f17f4ac890a12786036e29b814c8193008c1a6833d01924e946c486cb0d7e2a7c64040c980460d341a985a703ba16b43b185fd067a05949d2869303d21b2c265872b1e7a1a5429b81430b7234ec0858c5508660dbc12c402b86e60bda011c02b004603540d18953016e12e42d685af0b4e39cc4b68bf3022a0f1c1a4833707e607043498f3d0d96132c21b958301920de41bb837b026e098416b93f901b6019442b8beb15aa04ec6378afb07f2084209dca6f04ee299a09bc2e71901032606482670522575416b813700ca26543a087d1003a140caac8a7e826f19e403289950e821f4400e932d2ab203fc53d411581aa169c2d7896d0b5a39cc7aa895302ca07640fd885b00920d7408a837706d20cfa08ac335022a1f24a2440b59466362c6ba8d8108a229fa04cc7cf096e07ec0fa81ff131e0c32043c0650279008e01186cb0da6021c01585af0b4e132cae6809904ce0e341bb838f070e09f497180b5078e19e409b806502121d0450087d1053603d4118886f1186098c23e874c826f21e4ac392e70105042658d8b171652207c56840b58996573436585a70b5e1b4c0ee831106ba013403281370a8a02d453295870652298205ac16502121a2c3e481bb0336291405a41378a6e130c370876e8133021c01184cb0d96169c2d786d30d7600ac0b2813706920cdc971804d0cf204ec04c89f706de0db479e944918aa1fcc2ef830b25ce09840eb820305ae561c1fa82df0fb2077c0a984cf00ca215c52a883112aa0c5c6018c79116a31fa04cd5cd0b4e16bc12d814300ca097c04c41438a7e15041cd413b86ea0bbc0f941378056021c01184cb2b9a1b2c2d385af0da651dc0ee81370bfe09e4006800f00220ea462a87f30d2a10543bd877526c229d44a682af055904deae6836904b6130c032885714aa20c413b8099853631d2011c08700560acc1bb838f070e09f401185ad0d262584ac787af15561d142948537055e3632011c5ad0b4e16bc1ae81650d26563c26687dd00461f240dd85c5076e04ea043c02b0592021c1c68377071e0e1c148834906720a442ff86cb0da605942d785a70996077404c8065026e2a7c20a898b1546286c15741379342512451c8108813314dc4c6851b01322a7c20a84ee8133268479e84da810f0b24365802b0b5e169c2658309026e0d243008183010e14ec0328c8118ea29dc14d4087866e0b043ac80870a7202ec04c830b03ae050a0c1c60102ca14fc29b8541073627dc79e84330e46050a09bc30905921b2c26585a70da600ac0b281370bfe09e4006819f030606e429d81b51316320479e94490b724dda0c1c759146a31540c1869483730e6c0dc8544833f09e40078e150022077429f8537131a29d40da8415033e09663108258826f00ac16483090b4e1b2c3698601026e150429d84eb055e019463a4137809a0d74191813707361d6454982e7133a0bda191c04d0a7e0e6c09bc13719010c2616484cb0b5e0e241ba838b221251dc1a483ef0c020c2403286ec861314dc0a1c065028631c2164c2b302ca) (q (ReplayFast.packedGroup 6 0x29f42788f330506493424c8b6f02ee554c929805900b606fa141c30d232601a48eb815f10de20b42fa826900ca0a0c2ac9475030a480404792410cc218fc62095e313090a0e186919300d2475c07a902f04d2019453e81a302ea44c4280826d8b4e494a0bac04302ee2b4a0a4c0d502921a4a034c069205e50ec0348283205d01a61918175217a221c81780f5061a464c13a80650dae21bc41681c7088e491c220923b00d206820e3d0bd061a464c92081c7135105d619581751e66110491d95cd050a3fbc98283a10c360ba42ed876504da20343254175861a05d41ae432ba05e0a1e143805d120905d60328175130640bc142817917d505d61428769008e192c3568c0481af05d406b43298ed24fea192c06515410c8e2249256862f0264a6d430d85fa40bc224844124ae0c2491d430b8aa2380a184c5fb05164f1a181c28b272505b60e5897f02da525a0bdc17b27090bf6144943a85ef495c0a18271888a491a114c0b11391060e1d78ac280e7298c4ca8267133209c47f795cd17c20b9403985ff03060262039c99504e201cc05380491eaa08a2039c99504e257342468a6317c201941d582f725c241c495f90fd00f201cc3ad42f780ca09ec314862f20e6415c49e8fd284e309c46a642f1900e200c6c442eda5ce5492171c14316c90b7e00582b78dbe036c36c42198bf21d7c289821916f90ab604a829d290251d213cc48b1e9108663da87a92a06283a0ecc74509ce0ada09bc805026e05240b281d9055a1d7c38d87110e31076609b859b2bee052410c82df03b244241cd41d98e4e50e416f85450432166c2d782790022076440283f3067a0e644a683b485bf08640ec8524843305242cd8137100a0fcc4e887a083b305243569439026e09e42d788050b360fcc0ee81d9290607ec10c93f8858b17bc39a401182ca004400c8f551231052613c859b02920fcc0ee42a19b622d8418a8d748293166c09b83f302920b1413c9439100a16bc0ec948304324f8ca1c82c504f20fcc1cc859b100a04dc3e581490d3a16bc0ec81fb096e0ab40b28725047e10bc15083892bf10ab609b82ac85972abcad042c988ee44a2162c4cd28710a8639382a0826f050ca1c411584f250e42d7859b07e607640fe81fb03ba1094162813702290b1613c94390b5e166c32f92f912b10ace8e4841e855b166cafb42a18e3a151213cd4390b360d4c0a195f6830b00dc776818484ef533c17187f284d75504a4084e284c72a6467a42618f7a240a12fc8030bf21e9c34486c91002283a12dc5f90fe62164182425989964c820c5c18b280108ce11985ff028609f404c91f927c65734821827d064908f63b493f4846717fc11987a50c4108ce1a485ff0672026417642318462021e0438541172108c660f841b1835084637480ff1389021e108823106ca2b9c043823c846308cc118423d98260bf452d8395183108ce5738077041a021c6098211184205741808c25101a0bf452d8c1906fa100410e865717ea307421084cb0cda35cc990858b149d08c629f8c26810f0844610808715ce08c460c81470016524442188f5062a309453b82332676537c6139649183908ce1188c1915ce08446108315184a01dc10784b90996307406f83ea810f021c118cae705de30941198c27042230844db8231180508ce17783950a4108461088539184d08461088c250466306418a8ae6846730945738521046310ac1be8c1484232034573821105de0e1c52d421195ce306404382fd1826101c10881530f41084657380770c4a1d2c1bb8c1483e7197c5bc41eb8caa0a820f4c03f0605033685089d50199077e62d8d291cbd06ee53e81228373121c50b41498fc6125a072c0e516162c1429b841b1611039636d84b92a1e4de40b280e51622203426587ff0db22c1c57e8149084621249528b0911c623dc28f84cf09a22c342d3940911be399a072c809282a2bf436c86ab160e039434c86db097219c41bd8afe82931ab457e83ff0d322c4c2d186db26f22c443fa872f0376246c0a4877115ca2c04a7f81b883772c443558b070d3206ea0a4cb110e5e1fd42d1889b12361dc45808193162228941f38aff07820524b3141b996061ab457e86ab03722c1a0ddc4b911f607aa0dcc6db097222dcb2841b58bee27aca5f41a18c2a2f1a0cfc4f3046d066e32086370da2006c2fe85b9106a1cac69d819b0c6e20d432085fd0da22e6c395419b803618dc1c380d5067a0a3c197806503362c7416384548337144c1584185806e08d20c1d5491c8e1ebc3dd8e430cc208ac35583af0306536c6418017030a12da0c1ca770f9d059e3af86f082a3177c468957c813319840b38279001e4d8420b85ff0672101c04c826b0d5a006c0a894d9153e058a0b3c5ff1c8609f41458661263e56140fd80db0e9246b20a9c167070e0e3c1bb814302a61a4c40289612bf2002c8218a77151e0b9429685b30176206c0c181f5082a27620b3c387071e0ddc0a1815305061a4c402816703072a5c3bd8aaa82cf2584ac7874501921fb4ac7962d0a5214dcafc8d8d08320b9caa98e430bfa56dc4de84450a0a4c0a0a9c1430e922fec406800b0fe5050e06d808d8da2023443f40db8132101c2008c8101b6254c04c829904820e345df8291069e0d441a4811481b7026420384011902026406d835106920a242d387e50fd6) (ReplayFast.packedGroup 6 0x13614586c90d9e03b40a8831102a2059436786d10d9217dc31b807d051603b407b80650c82177c2dc8835033625ec32f93a506ba0ddc44394d9071a28e43a2804d0a6211ec08481f103f6280c0358196821301340b283c303b60c3400c81090fae54c20a8c1650da21b242fb863700fa0a2c07b80650c820f1c735816b0bbe197c1c68151110e53641c382e7021228ba0b5d5cb00f9042603b84c71f9211e482740f781da01f4145864100ca03dc3e18625163a33e467d87f5071a2ec41bb9325199903de0b28271163a33e41ae8377063a0e34666813d176103b614580650da2025c133888701da03dc4a08ec081ef29f4278826c81db0a642018407090a2b047608e2d29d2014c4fa8f088177100420388f080fb190431b85f70d921b4436781650b2216cc0fb807d0a8a16c422b86d128ce035436886c90d9e16cc0b2863728ce07dc320859100fa15142d894ab0562019451d40878bee06fa03ec6d10d9e16cc0fb81f503e252aca3385910c8218dc36486250a6e021c03e83c702d60b1c05d80ed02121cb410280f700ca0ad2102cb7104090b1e36886cf0b6607dca3394ab03e214dc03e944902d50ad65948ad112f22c6a0b5c6410c6e17dc36781650bbe20d415a8c5480fb1b4436785b303ee18dc2fb86c902ca01f4a818a87289101f6368808700fa14dc36785b303ea52aca3386370bee20d442680d502d6431c24288f0810f059432086d10d9e16cc0fb82db0fce021c1a1944902ca1b4436785b303ea52aca3386370bee177c42680d50cbe081615888f082d71b4436785b303ee07c410294ab28ce164432086370bee1b240b2816b0bbe16e406a865f28e20ac4163416b8c4a1beca3d833f02b626e4544816b023a11c403b87db26521fd4679434384be2932043c637010e03b629b86d10d9e16cc0f885f70d92059432f85df26fa03b2084d40f1319021e29b82db02121b4436486cf0b6607d425987e703e215a41e3872d040a52aca3385910c821894043806519e233ac5d781e319cd021e0328087138233e42bb8d1682131b4436783c72956164432083770516019408442b58fce512472382b50e890cfea81828b06b90b6e0b286cf0da216cc0fb86c90fe617dc1a14151870e0ddc1c6810880fb1da42fb94d923d60cfc443905900ca3e0436486cf0c4a05940a880f716522bec58e84410c6e0a2c1c38377071a0ac40df807d1636042432f83af08160b6a0a8c7690bee53648f5833f110e41640328f8102a24fec14591b7049e17d4433886d123e24ac1b294490d2a16e432f921b21464aaa1b2c7691f021b2436781650f12097c41a92cb0dc61be4408870e82a301942fb86c90d9e05942e685cf0c6e3cf40a88beb05ce14921a1c637037d0cfe137888720b10cae835844125410c8e908844120350c361e4849085ef48bc3cb922a8247048c20384012bf106ee4a9955282471fc43f282b702461014200897482470a2c1338353008e02dc18680650246215436b886710d6034cab1891f124602a40dd82f6861b18dc32087e503ee3d74ab185b285ef1aec14c82f714e63e947ce80a721463c5a17bc2991eea3db47ce808f014e3c1c16c95e4837702dc09186d710d6248c436892b06a6215408286bb05ee3edc7988edd12e606ec3cd84751e9252b47ba42f794e6121c3b58f971ef2551478c42bd835e0a7e2808283807a04a49d9841e84bf17f412f8a5e850305dc5088bbf220a016c02c934281af46f40e780d6819b17dc9e180cc84ef25a42fc86f50f4502ae055827684ff17c438741318fce1f841dc813084e31ef4289870928923cf432d82bd2ae909b62008407016903b607684b51df1071e1f7839a837f197413f40cb8d9e17dc0b293332bbe21ec3244069850225da01bc5f92b4d009601b9257004a09c201bc037110e40ba01bc025088e491a012c06923ae0c348c9802510ce057a012c0252482032c1869193006e49642f7806923ae09a4032891f10e623a474b923b07be1274900803f0caa578414f90bd000a00249c783430a8e0c7c2de851d09be149c9264025806e496423b830d232601a48eb815f037e42f40658025006e496403491d7061a464c13480651e66219c437886b123e21cc461892312a23a5c2f192012476495c0538615038e09b49e985a70866494c0cf924d11661b92136c03724b20c348c9886b1246019403491d704d2219c53e85ef0ca61a14463848d08b215c413641c7814e0104a9b86af287e50ec02f84a5106602120dfc03724b20c348c985ef00d2475c1348065253e219c4c0886a81970c348c9803724b217bc03491d704d2019406590bd09164a7c437886b105a248c0df9241136a26a20dfc06923ae0b644c89200819701a48eb82d92402029c06595e9205d032e06584412475032e186919300d2475c0af886b12460b64900803724b217bc03283df248229cc23b830100ca2c7201bc06923ae00dc06582d705b2537490040cb80d2475c065902f00a60bdc36885f7061a464c01f85f504d201941a186050e41032e17b830d232601a48eb815f10ce21cc48f803704d20194020962b24020b6474b895124761b149204037806e42f4244826c806f0c348c990bd006e01a48eb826900ca06fc2fa815f1ae221bc900882d0196071c0478c4129b506fe186919300d2475c07a902f02be21bc461826900ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c01682af0f3201942f5866f067222740bd85bf0dc61ba4373868520f244a48958921124e025401c88c71186117c1b1854709e2139c29382fd05b505ee1a7866f029a22741a8802d055e1e6403285eb02f61c3c49f893b1186248c342865312ca41f20bdc34f06a200b427f822102f645242238fe1088a221c8a7417b869e0d4401682af0f3213fc11080650bd6194c14e8925124624ac3858747059205ec085c5c3088e042a164c351069e00b4157879900ca0a7449388c30cde053444e8665110e27e2110c34f04420b248a782fd08923f82164c88706123f84220913a84430d441a7802d0bd60abc3cc866f029a227403286530d0a2494495870b0e8e248c19c817b04420ca42d389e08443169c896417b86720d3c14585fb0c924fd430289150442089488b416d851652320a6c30307a20d441a7802d055e019419c814d04020b244e38477223e195418689210d7a19fa0a6c2e707a201241a8834f005a0abc3cc80650bd60ce44e38311067e138c19389211d12247c46384491fb60a2489489511dfa05ec16b848d29ae05340e1816c867f447488f83298dd208943cc85eb0ca60a749a889251256189c38543278f3217ac32a84e312420c3648f888b06190c46897914f22420e7c43e430d8dd2223a173c34906a20f441a782af00ca19bc3e6802d0f320b2c67d42e586262daa16fc04928490b6e89382c788823f6a15ac66b139e55f2157c2fd06920d3c7ee8449226a1104184913284f74ebc195848b1f9909c67de8abb200109b6495932e847317bc47988e910e224e411c867b22dd080623b820084c303fc3748f2284b316742ca8c00847b03fc374832684570d4419c92bf157e48f2100c483255a121c2d392b6830b07f40c240ab840202aa06bc12301ad08162f68a72831715cc0c541b9890606e20f0c1231491076e0268a3e82d720140b541d1901a0962074c0e92911069e0e281231325066e51889f0832f1edc3d5418583e219da0bfc123147905ae3bc8bee82a31b7c02686dc81cf1ab4073848e8277198411585f7009a1b24aa483910196185c3bd862102fd04d6109891882230194405410b888a3fa200ac6b3095e1854986801511fa042a00ac6b3095e185400a410b8d4a0bea034c6eb0aa217545ee84ed2bae044a016c1d1026a45b401684870b4e459a016c02d02163fb40889115027601a488d413b822244540858fed089245ac2fd82410276089c0168eab0882451c30a86470c86185400593150c7205fc35894b527a504ee892813b2236042c7f682d90882451c1728065197504ee088911502163fb40168069889245ac2fd8068822304448a9822f02163fb4019813522da00b4224844122d6451c30a85a722ce019409d82670c96180c323413b8ca617b411a8a7d10ce21ac4638923053a08ec2b8852708b21234219411182163fb401684412b7a451a085c10b2112010408895b522a504460859089008205942d3916705fa4454755819b228e017c5df817d02de028c0148151094a044c0889161034e0092085c2fd222a04d48b685ed0b4e459c0cb810b22a6169c09a916d05fa4454169888722d629f421f823b228e149c24e8ee4826b05ac0a1915a822b1a4c266811501a9042e23f8095253e0784329847f05a606142bc8ac4805b042c7f6813b02163fb40ed908901ea00b4032820522da1aec09a9125047a445435484470882454c8ad83df228d08f603281db2112042c7f680f505162bec14585fb02163fb4137823d223504d624585ed0269076e0ed82610606445206cc5fb05160362130c10b1fda09d40328205135e00c411a886b124645b435d844714e6456c8a98449088245ac8a3895303410816102826702163fb4137827b223645ac30b8328840b042c7f68065040a2bec07c915b0da21b4c16f4205809a076e8b5810b08923fb209dc44922d5042e085805f0275042e085813b8336451a085c10b027642240c08bbe827704ec0e8c16b22b504ee0cb82fd222a221c8b58065273229f443488190276132cae6413b89e2315c0cb888722d60bf488a85e90d76446c30481810c661d1c2a284cb086e04ec1574197910e45ac17e909a8217221c8b5819b228e017c62b81972112042c8b384450b4e456a0cbc165090a122c8b6915b0da6065a0cdc887087e45aa0cbceab091211e48b3915306c2197c24e8bcd030505ae22384451fda221c8b54151910e45ac29d8ee50d8d048602095b48217121c240847522da456c8a98109893a560a06dc5f71202190c30993c280fb013406d807d02a503de5df8e1900b2016c4bf407d8fca01f2076c04d01b6059414894490bfe04843f28152816b07ec97c84b080fb1fc436f406b826e0352026c07d00d601342cc80d480d7013405b807d0516558c04b892d0c8218dc2fb86c90d9e0594130806b0a8a16c44bd80d51eaa1a543a181c30cc2076a035c07d009a02dc1459563012e190431b85f70d921b3c035897b070256e2035c0b72ac624b439d404d80fa013428a826d00fa013428a86410c6e17dc36486cf02ca01ac37d810d0b7220d44bd81bf016a0cd464b83410b3d02d63a180ec80d71904364807d009a145431b85f702ca01ac2ef85b9106a03dc08493a529b2188405a410983a257d207bc10b070a4d2a035c64100fa013428a806b01db05e42a2406b82ca18dc36485b12891) (ReplayFast.packedGroup 6 0x2444a0b82830f261e2c41c883d107e1124339888b0b8224fcb1387332a56026c3a7860b1286225c44f8b488043042c01280ff05fa0d2419c8351014a00d481f8e251c4217c42828021052601a47e182b519da40cc0d18477050501a6282803d0dd203fc245817b12ca03ec14187930f1622f44608207034a222c495960d2c4e54ac0a294690e62228c45288a1113207bc48e836701221944124402185fa0d2401a80a506a240fc085803d004a1ba426985050be2388471280ff044a404c32a8069266a03ec14188bd118222fc103891f1116219449589232c1a589c387952b028a0e9c1d2879300f206dc11193472bc2038c34d802080f31ccc429884f1132245c305836680d302941a4803505fa404c32a8351207e042c01e80250dd2134c81c85f10906122c23b90351f8640cc0248069206e509481f85050dd2388c11281a30396070c488883911d22194a9a86050a3a10a4502903080d30bf401a8349014a0d4481f810b007a009437484d32072388c1104035814a042c01280ff05fa02641a4833906a20d3c04a80351c7e0534810803d057e195403c821120ae0854241848b20be3f4c03481291072247c445888f044204fa034c48b1fa613c403491c6842b0bf41a8834f0692042c01280a5012a00d404c80ff20420ce403c839f057e17b414184f1238e093466d4211873e0afc23b81eb1046247c490821080f300d40d58fd320420e7c07f814d03460afc0248078806b1ba42f58799007a14143bf85dd006a09fc0d18fbf127e01244618363284a405a04ac0a50216009407f82fd01320d241a8834f012a05343cc877f034633b49f7414da0da2acc2f682bc812b0294085802501fe0bf41a8834f029a17b44e38fd30356122c14191c70616415c24582d5012a1b04414882f118e24a422e8211840a12fc6b2414d814a009408586e90bd61e640a689390a0a1c3a0a6c0a5004a0bf4085888b11d2589c4e387990dd2141413f817b0efe24ec1e78923053a3f1c701830b0a8e129c7e540a5804a0bf404c810b06920d44839903d029a407c052877f12221e6c41c883d20d623a44609335138e1bcc701830b0a8e129c832414d86a2026417e90730216141401286e9069240f41cf80ed2c4e3f44449888b009220fc49c891104fe068c1ed823d284a4152052c1a3035633b47e8407990ee50941de905708ee336a034ce3f090611dc82f806920ad00d601a81ab0421009617e833900f20d4404c834920460a7c052828b004a042c9c9814c80f3111c19c8351004a042c28283390692042c052828b0bf60a7c1558079005e0c243b4864b0c924fd435d860500ca11048e98ebf00a609bc9188215128e47f2155c0a505fa0d2419c8309157901e6052833900f21104184923280f30ce41a88025053e1e6403c834901320294563828b00ca31fa02ac0550c1e09bc786429f814a0ce417e8099061222b2110c50700d10536282879904423f04564814c814b0aac2d3833906a2009404c810b06921f34052922f245a0bdc9158503090e0aba052c3390216026417e8351004a029414f844915610a7e1a4809906a21f3419c802502160b249288799053e14146da42c986720d44012834901321f3408585030f360abe6da829f853e14fc6e4429f8c6232a41bb838d16d6353c09e8be8814b493c92a902b0f3606bc2f5802f1efa49242698487053e1104371858901fa48dc2a380a485570ce417e8a152486112450a90248513141c274801f2c8101460c49519288e113c4ad822300a207ba13ec27d260907ae15f839f013e07aa119d335118224ac4628841117a222c28280ff0dd25834b1380af2a5603ec13f92810fea081c3cb926b11062f02057c505015d08867e082d5205905360bd85bf156903b60d5803501fe1ba41cf8e9b025102be2f880ff0dd20fda04cc099051247e204cc1430bfe0d2419c8227015e0e1c13e8099029a002c0a8880301d905361558a96815f0d241198349274a320204cc28b0bfe0d2419c83170132050c05789fd28ca1d241e0410b869e0534110810b05fa2772155d3f727860cba085c2fd04420d3c0a1810a84430c24443814d069e0b6c1848769110e0a2c32586d10f0505361a8834f005a17ac03282af0f3208840a6848b0072134c1558683124a24ac385874705920a2c2fd86490c2a50ec38985a705b70b6c2238ab685b728ac7f142c986a20d3c016814d091600e4157879900ca0aac3418927118608840bd84d3059227e4332810a85930bf42d3904908923f9a155c2ab06a20d3c01682af0f3208840a6817b0592169c35e9048859319bcb1442ab8d7629c20bdc5eb0e1e504c4b2414d82f60d3c0a68351005a0194157833920f20b2483f8483064e41dc059866b0dc2111c7dd866529be0aaa164c34f0672053483c8351005a0abc03282c920ee0c9c24385a721050b261a78339029a41e4110817b06a200b4157879900ca0d24701894704fa0b2419684ff0aa2420a164c547005a17ac337870f127224ec474892301c242042a890830f9a121c3b582e519510b1e9e489070aae1042110c14d06a20d3c01682af0f3201942f583390b7e1ba483c848b0d0a249c461896509e216fc0328351069e00b42f582af0f320ce40a686e920f2122c342892711861b9c89586e302f61a5c896956d178a149c00c91272c260b1a0bdc14d06a2)) (q (ReplayFast.packedGroup 6 0x9e600e8ac282a700740a94191803a0642139c01d1205098e00e8a1e84c30074199419b803a066a126c01d1451065e00e81968493007450c423d803a261a119c01d13fd08ae00e896a844b00745044223803a27c2110c01d0cc5086e00e89fa842b00744894211803a0a8a101c01d0ad5080600e873683fb00741d741f7803a0c120f7c01d0761075600e81d483d7007450241e7803a24ca0efc01d0f3d06e600e92e6836f007449841a5803a18620bec01d194905ee00e8d2682db00746f140a3803a028a0adc01d0df1053600e9502827f0074a1b4127803a506a091c01d11dd044e00e95de8217007437d4105803a044a080c01d0fed03ee00e93a881f300743a940f5803a1fca076c01d0405039620d8ba080df140403740c182b6030206cc30f1655030611884ab159502ee00e87648173081cb084023818202ec1c7801d017203642078023136503660328b1d01b2333405d80b90c4a190467c82ef19ca1ff4992838d1761038eb328273063a1c1403840d986ee02ea060c0bb070e0302068c01d0426270a060c065126902ee47280b905de215a05cc8f1070e01940f340a5803a4a4424e809f0cce075429685ad0e71027e24e831e813732347f44099803a05f4a0d4097803a273204ac5071789023e0dc92af08ea4b22038c02106b901be27f802c80a71b9c27e81010c19013e0608263046100763f587e50fde1004555801d0c4a1fc43f282b6803b02ec00e804f1e8e014c72b807104f1014e05b812300de025a027c04f00a601c6203840119020134afc405388061fc414c8241009e2fdc00e81f703fa101c2008f1300ca0b6465c8cb7073e0f2c79686750461013e14c8403080e013c05b81232a76041404b806500de3c4c5fc8f2c809f02ec201840718ca077ca74806f0836013c0828e531cea393c19885dd1cf1013e203829908023204133840303be53a42458f171da60b64239828f00a638ea00ec0bb0696007414c84030fe21f94203840100e2025c05b848b190257e41338151009a077c76994e902be3c5c43382d910e611cc74b804f03423d82038c01d00df101c200828b190101a62fa8039046a122c435892310ce247c0348d70803b0d2c03780b700ca0a6420384011d460074766815f10de230c640834d1f66581c34b8c651f3e01f49ab406f9cde048c00e809680d3122c9a383012bc100d629395aa805f45140d690d8804b06b48354021803a0a2c034810b004200bc012809906920d442f88505006a098403b807b16122b345894035803a0a2c0858025004200bc01a80690a0a03fc1a4806f112620fc488812707b201dc03d93a5160501be01a80690f2a1e3c04c801d051617ec037810b004a008401791910d76110428285f10c4a1ba407f82252c1a589c1e983cd02520a0c41d883d107e222449f952b0e8e4fd432486050c2a17047b1917b060601e403890d90d4602e418d407987fa4dd2037c10b004a008403485eb006a1e6400e828b0dd200bc282827f0efe098449c815d1116589c1e78bea803b0084224803500d2023c3cc85eb00de012405b802505fa02640858349069e14143bf82330bba068c1008ced003a01e480c408f80de0124034802502160254047809b2c4e224c41f88611221026e0378025006a008404c839f138e517204ac069021600d4010802f004a03fc04c844100e2014c04a888b2c1a589c1af839f138e485413e91d0812b14140178839115501c607f82251026207441c8939112202ba037c09900de042c17e8025004200d403483511172279c0d580ff0a0a0a0c076868f08922bbc52583df244901be01a80690f3202641a888b90042009417e810b06920d3c037879901fe01c43bf85f3088e169c40b40918a4e0a22037c1ab0efd01a61a8809900d20bf40378309077501ce4e793c880df01a404c835113ca0082034c06f0ed20c242fd828b00d200d401082fd01320d241a882270c964fd45c387a300e609bc22091e680e726b42d387cd14461cfa037c069006a042c01280ff05fa02641a888b914c601cc03786bd012101be032809900de0e3c2078b26812301c42d392dc80e3121c15e406f81ca2c3a034c02106a203d4034806f089243f2037c2fd06a20c244f940698092036401080f906a201c49678351138e489c024803502160084017802501fe089417e8349069e01bc4ca807900d208aa038c449004101a60f5809f293500d601a834906a20bf456d8351069200d417e830914f100d6010810b004a00d42f880690dd200bc07f8505091625940bd80fb050622f44608793111624acb0696272a561124038926b04461932034c02105fa02641a48069224500d61a48099006a0bf48918349013200d418190ca80d311041849262806b0d2408580250dd201a401080350612068c048828b0ed217ec2f5802f01fe089404a93f50c0a086c0248ced01a2023c0548a472745025603485fb05163a4a048c441217d01a601286e90216008401782fd0692134c8c585a70afd00d601a8655052601a203cc0a9093a03441cc846880d317ac01286e902160084017822501320d2419c83510a0a134c4888839107e11242238865127e1814a95874702da49ec2d389ec806b17ac01286e90216008401780ff06921414a0b828308820ff423b80350b923c1479d83df1e6d00d62f586e9005e03fc11285050efe) (q (ReplayFast.packedGroup 6 0x12f42ec85ff23ea017c0c141238cbe048c2e88695289217fc25e80a1087e08b409f886d2731028628284f90112028414a413f9192178409f41238b421a5c24484ff01d22314460879b10e224342e48585035a02241aa93990979032e32f81630cbe1e2407485d10f5a032c78e40e98b421a5c24484ff23d1020e32f814b06c217fc032959b0b4a16840748d011c0611b45ee814914d616b414f801700560bec9d2837d01060a42074c65f02960d8400580650b46048c34987790b5a169c20a80f5029e12840748b231a220c0418a8cc119d60f944dd40e9801603a43bc85ad01ea169c29481870ac626ec9b8829e829f16942d18cff0a522972091c65f00ca16942d184cb0b4e16bc58f8cff10f211ac532812301da14dc0158bb30a561adc67e414b801601942d285a30d221a54369816502921de40fe84cb19fd05262d285a10996340209fc0910529049e23c853d11a63ce208ac49309121742065c04d0195039e293809e81cb168423a8582812f025c0a440d189fe1414750409780ca025c265958300ae16942d085a301aa340467f92930a6e14e46838cfd0e0e341204bc09700ae135403285f1101a002c06881510dbe0bfca0c9633097a237401f888510e225440af823505ae172c13a89830bb1034672595db01a9025e0a4806517e616942d0809701aa132cac180e51a0102d622485d6812f002c33094dd101a26cc983813b0d29015e12180971f72015c72080b50da20342072c7851a5902d612180971f7202d408a8e7a816b04d47bd80571c82039405a40d188923ed202bc13f0486025c7dc8057024e3ed40738f7b01a23b6401f84dd1e3658cc45d88dc827f39ec0738f7b026b11e401141278c2a1b444ed40e780ae039604b8fb9048602c6655849d015a02c415140d180ae017c12180971f72089c02280d11ef6197c655849d033202b4151405780ae008476c40d1804611e423a8e7b1f5a03dc00880d480af3d9404b8fb9048616942d180d11f6a17dc36888af1dfe015c307842d119a21c40af40d1887e3d9205ac4411ec9025e1218023090e169c7d6408188ee3ab203fc06504ea08d2031c9d7005702b411440158da217dc32f955f099a128424f8805045206d431f8779022500461c4802b00c6084c29d85ad0022169c00a81330a8601fc0eb81fb06f2064400584b680ff0de400a80630056132c2a1853b0b5a0044afc80ef0f9e380c9bf824d05320b82031c38d0056133403f86ad00c600442d685a7026614ec2a1821305d24c7c040814f133e35ac04b82a717e6077204bc0630056133403f86ad0426150c29d85ad00220e34174931f0102053c6b5899f282a56744b84081899a1ab409b8081282a09f49fa8b8703264eac0c680f48103133436882b680ff0e3429240638056169c099821303f607fc29181d704fe04cc01585a70a46084c0fd81d703fe028c26685ad0a860de44b6838d0d5a0adc1f180e6802300ac2d685a7026614ec2a08213032a354c031817102f6028c03f8011044501fe2b284a114d9018e3f492911a5900ae099821300c605bc015858f012e354a015c06302de084c04b802b07123624015813700c60204099807f0d26059409a85a902de03440fd85410a76150c05a85cd0baa008c37b8211015a076401440b58d262884072406380c600ac6a14063802a410a015c01500c6410c1c4880d0a86150409b838d2b3a00ac0b1936880c720342a18213059a0ad4aed9467026e1db4093959d08da058c0724015842614ec09f81eb026e018c2d3858f0b5202d40a584a90029052e0bd813f80c614ec2c785a90a8604fc1bc8190827f084c03185a90a7604dc2c785a7016a070c0fd87570d26039637b8022816b0af4219813f03264eb2031c53b0426018c05a81fb094a0af205ac53b00c6027c2d681330a8204dc10980b501da07540db814b0946088c2b2896d045502d603185ad0a7604dc0c98195016a10cc9d6813e816b04cc0fc821300c614ec09b81950a8205b404f8543099602d42ea93a1047603941c482a081cb04dc3498213026635040c780e4816b018c2d6853b026e064c0ca822b0862128c265813303f2084c2a0816d013e150c0b280b50bbe1a340fb810b047603940ee8d4107da0a82072c133043601c205ac063094616b429d8137032606542a185c727560de411240978082025a031d467295604cc29d8541042605c403181dd03ae354c13181fb02da0a841a6823a80c705c410985b30fc604cc2a18541026e02d40db806303820b2425992f90baa4e8407242c98a8202d4031853b042606dc0e081710266150c09b84330b9e091c072c18f00e102d629d84350872173405a85430a8204dc29d8439048e173c21a8171042616cc3ef9467295604cc07680ef095234b4273823b01ca0a862a082a084c7187413182b0824f01040e1812681a30594040807f01a10af60db8434856b02fc0a842af9a82008a155c48b0045097e3df801b04bd0a8e2d781d4805f00bc950429f80160ba4afc40259fd600947e842998d6a0ba2149ccf1175e33bc2158cca851308c4105820916350a0e20c8084850327bc148401d803a0a02066c01d0199097e00e825e81ef007407b40db803a036a114c01d045109fe00e8a0a830700740c14219803a0862065c01d0195096e00e825a84fb007417641b5803a06d20b3c01d02cd) (ReplayFast.packedGroup 6 0x1764116802b23ea017c2aa85a9030504d63de85130d9e1b243af8272824f13ecb0c88ed1216015c2d081152c3a1742092c75f00010406ab7829481f7211407c40e989ee5862068c5f90daa03e40898648812b0d6c00040638dde041c54140578002015c1a98e4480af015c278800100c622f447496190a1239a2031c05709e200f404a8e6d2b1639dc00080631cc2197c2fe814b0925025e32f825f1749025602b85130001018e02b8001026a144c73640578926000402b8e6d00c639c40b3875f0f12097c73b80838b42140401e85ed090e47b2031c063087e3972031c06308923832031c0571cda168c280806312de22f447496191cd2149c6d64063892611d40318e6080f7197407c40578b4e124a000c07b0106025c04a800100ae13fc27c80d11f4e3e441a78ecb01d2219c46384410102049a074d36706963d1203dc083012e000402b803301f601ec09280e9025e3ddc23a8100825f011cada4125812e020c01980fb00f6011c0008fa7014256d47b7410180ae17c420f88c1121a00042d080e90b061e6c1a58f4a80f7025c041803300ae040403d844111d204bc2f080950002015c09280e91f32039c7bb813588ea008a092c09500023e9c7c880a101ce3dba03dc097010600cc07d80571072219c03d8021024904be00080571eb603a47b141258002015c76580e91da901ee4d8807b05ba0492080c00100ae3a840748ea88107025c02b8083020213fc27c80d11c6a3e44aa9817500b7016c02c81a68203020c0b28097000204d47d38e35029e3a841a78ecb007e02847b780a904a206f40e2812f0201053e00080971f4e00f405081211edd04d6041800100ae04d401e80e91c7a000402b803d01d2053c4438fb0829f010402b803d01d2000421f8e631ec504d60418001029e04d41a7813f1d5104d600080571daa39fc70b81352aa656c4484805f1d6220540468ebc829f000402b803f01d23aa40dd8e3c8107015c04b8083000239dc7368e0d090e13fc76393d501f6242401e803f102a39247478e4d011a51ca074c5f101d104fe2438022826b121c9ea41279ede039c7ad40fb80ae17c404180011cee39b4074c48705664f52072ce35090e38f206bc88d0119032e07b8011284d028604088d306c5025e2d380958106015c2498097012a13e414a850501ae022204ac09700ae00041f885eb0106124c2d080a1097a00fc0658295012a107c45e88c701020bfc2a885071b5d0256065829501ca11dc17f86eb0baa559c04a40cb807e178411c8e8a8143025c041849300020fc402b85a10092032c07482950bc202847a080892a5e0bfa074c5d9006617ac07280fb083e22f4463808101d103ee23b80e985be0bfa072c1a3039e074c04485c90f321dfc2b782590a0e2f946da847705fd032e04184930092089c04b805700020fc42f585a1069e022405082950196068c0e581c303a603ec2e487990efe15bc08c802908ca029c17f84d508ee0afc47340cb804611dca1382fe814301242d085e111d23d0449c82ff25fa02a49af85c8812f015c00083f10ba2025c24393d5121a230411b9335097a0d3c044409789fe015a041c08300ae00041f880970ba21e5c07440978106015c00083f1012e0a5428380e5097a032c044810f01420bfc2748527045a4d344338441102a17640468177298201742e540e58106015c00083f1024e032e04b82950a0e17ac05b85a10b46122c99a8505019622f4460855117ca2054445892b1bb615bc293853b2c1a54ac11680e517e1049e041805700020fc404b82950a0e17ac2d28089021e0d542e482d50f320c6417f8be509d215bc293848b064e0b1c26a40978072025a041c2ab010503960f281ed0fa6023498e94fd0886531a050c5a508ba54b446e409789163a2a046c5a50b462f22041c0570be200040418f63012e3e640738f77024e13fc04640978002025c02b408380ae00040418f99012f13e42f088c911821a5c04640838002110471e8083011b169c7d340838002015c2d08697091213fc460890d0b0a068c0d681751d51001616993588003020c09a80970926015c041808d1c8a000427f80048003124c00080058b4e39b2000c5a50b42168c23a8001117a230440a88c711d2243422d84590bc2160c00285bb1cd21e2421680a11cb9000623a85f10b4a168411b841f1c9200041aa845b1cb223643cd890d01c9020e04182ff00ae025c730808d1d2a04fc0a4c5a71edd04fe2d08697091213fc45e88c111d224342f085851ed6068c09f8f51088205d4715413f81d213fc34b88bd11d217847b5878901435124a9c408d8106025c02b85a1019604fc04685050b4e3dbc34b84890245023602b8097010604fc04685e5014104fe04680cb1cc204fc43688d92c6639443308065029625242ff8e48827f10fc72e85a11192129c734813f0d961b4c0328023029211d4736855301ea06942998a42827f168446484a71cd22434448883d1256141421f8e5d0d2625843c480e51cda4d5c72c80af1caa0464283852727ad0236065813f011a39c209fc505027e02347b941238246230209fc5f1024d048e0d6963a8197124c17f85f1014314140934083812e015c04184930cbe032c2eb81230f1203a42e887ad0f721f0c00d85c9027e13e4050829512c215440ad86ab08cd04fe32f843f045a04fc436869f0892)))) (q (q (ReplayFast.packedGroup 6 0xae001802b00ae3d7a019c5a700021bd42848527006a039c2738019022e508c12384388057010405a80010b4a168c3b185a706a6015c7d08ea50a0200ac7ca85090a4e00d46e58545022e12940bd402b8a0200ac76780410066001409388c91182067cac584751f6204247b940578892010601580010b4201042ec8e1700ae169c1a98e351c22140411b88c1121a16140d7834d1c49010602d805d000a01040018001045a3d5c3b181810a1202142a280590b5e16b405f826080bb000c002800100b63af40c094ef01ee0d4c7718f5b1d2203a476f815e80b750b400240578bb2000c71485a71c6a00140728475021238aa022c5a71eb500f63ce808280570d44000401d802e0594a2680670032011c0de81c50479002602d94c0800f001c3df800900362112003c8952786001a004c25f0f4e03e2003c8450bf252fc03d85de8007000400380030a12007401e801502ce1e2422085a7001200ac0728e2b0bda020402288d501ae386a022c0010ebe17e4ad286171c56190c35d867c807b0014161803c803b000c003801d007200f621f84411c7100e6000850902ce01ac002402b800e10fc2208e39002a38f200ec1210009000e0038003000a000421f84411f2a38cc00a95a500823e64777808d1196235c04095b51ed500261618004800f000400385f9087e175a003c003052a11042ec80071196235c21f85d700021424002875f2ade097c1f8808102420bfa003c001011a10fc01c4003800613cc27d84f1000e018c47988eb10e2223401e4007888200740048867118e10fc0034009807a232c46b843f001100760028e112ac638d2004c00100ae001e002800701123a94750801501963aa40408e94800f00740024003800622f4462881511d221c4b0c803c800700042d285a10b4600acb0c806309b2135c0048003000e16fc2de842d087e110446688cb10e2235c230804500af38441a38e1e808b001402280891d4a3a5400a80cb1d52562c7504045800205dc045835b068e099c1278eb6805723cc4758871111a00ac01ec43f011a0014000803d008a569474185170039011675295b11ded00f604684411c36384401e843f1c7100f600085d90bf21d7c00a835b27ea38f470b8267007e4572015c8eb111a023422088f310e2000421f802b0bb238e470d85f90ebe00549fa8e3d04ce0a2c2f695e71c2d00ae21f88eb111a0234000802b0073172cad285d6805700f421f88eb111a02344798871000a00ac77b8e8f00ba3b3c48285f504ce579a015c08d000a0a1c00a8efb0142562c77380cb029100560668000800b00ac2d38045020e00ac02b80010b4200142448015007206b42c28909121a23a446080e912ca25bc02f80b11ebe1d7c04b405f820e00ac7b180e71f3100e601585ad020e03ec0008e91093a20dc02f8e1108923a942fc875f0c2a067432186490a6e14b4366825a802b015c08380fb0056000421f80151d4a1d7c04b8ea912ca04d445e401580ae122401c85a50b42168c0d685851212243c48688151082230479285b5085a001c0944005808a041c0158057000a017c7ad843f1f4205240b28815002a22f44b28fa680bf00ac2d681070002127402f91b91dca4d4c51a81df029a14dc6e687790e5500160008e35000a0d447654005800a03ec7508045020e00ac43388e9088258647ad80e71f2100160008763000a3e842fc94d902be3bca002c05700024d640028f9b05763e9c7a28f8f1e210116034850109f63e440928f5b008a10fc7d0404580d2140427d8f91024a3d6c00086f5005616b4278810700ae1d7c0b3813704be04540a488cd10e24d347658441044e0d5c1a28e3504ee2384022828d0336157404c8a1082930004220808d1c6a5694779406981f6000475084f31d3a0494748843f1d4a01a44848135902a11040468e112b4a3a0a092c10701ce00aa034c00101f63a8402b848909e2041c01585a10ebe059c3c4825f0b0e045409281a906ae065c1f48e7f04ce4f2416980691d0d03363af86d104be0332093c4fb2c31049607d8057035606c4750411581f63aa42808fa681f703ec083c02b00ae008c23c8489029103ee083811501f6008a08ac0010a2e0452091c5a50b42168c2658dce822b0004015865f024617f408a86f527b614441ac855b003607f43d183dc824717f43d986d30d1904560008107022a197c2fe8a5d0d2904560158001099607ca083c5a7005503ee02b848b09123e9a015c05700560aac1f8402b8056041c14a402b80560454091801b00021ef42fe80890a321bd428881272ade154c07d85d6820f00ac09185c9000202241a3856f00ae16842d181070dde137c479887106b612f41678320824700041ac8088822b0454011402b80ae00e42d0812507e2122c01585d10a02048cac5402b826a175c21f822d000200ac14a850d006a149c08b86a10b5216ac0f74135800200ac14a850d00ae04941f8848b0bda1bd401c85f90ebe55bc3c487a90f6a1f04089801b0b92177c0d582d504d60ab426a866b05fd049609a85d7000217f40158295024a097c413413580560a5402b85a10bce049c08a85d10a0206b42318f24824f00042fe87bd0a1a55bc21f8449045a17643ae805f0a4e1a8413c402b80ae000427d9619119223044b283f10bfa049c3de802308f20bfcaaf865f02ca04d42eb8449087e) (q (ReplayFast.packedGroup 6 0x219c474801700be0a3c02686370972014403d85f5065622b403580ff01c215dc996401980ca099c00a86d710d6248c000833d00be0a3c320804d0c6e059435d82050032121c02e805b0a1226b436a8005029a0d341bb807b0a6e06341008211007615f200cc01500ca00041338a7d09e2017402d401580320a2c02f80150046121c24191b6802b0064147828b002e29a4032800100be18f4320804d0c6e059435d86d50d9a0014043864f221e383c2438ca11ffa084400180148033000402f828b051e1904026863702ca471405f8023090232848dd86d5000a08440019266802f0d4c000c065009a0a3c14580010032005c0118421090e499a00bc04d03a2203402f828b0c7a18dc01184871942005c8d740198002017c145863d009a18dc40681d10046328400c91ab002f005c21940198516017c14784411ff9005622091aa8003099c36b886f1186005400e805300b22594000815d04ce29f402f828f0c7a1904026863702ca20340e880110b2214ec21986cd07021c4c01682972ace007c08583b30669000613380590dae005400e80530d7621ac491820510ce23a4439805f051e18f4320804d0c6e000428d8545101a074428e802b0dc2005c389873f0646265c03491f320c2015494b40178a5a4f4c00b82148003190403c826700b229f436b8015003a014c35d8867111600fc10f804d0516215402f828f0c7a18dc0b286250daa1b340ad85df0c9e0b1400c809700f61c4c39f87930f16007c37487552c1a0a5c432931d0c16000200fcab1088248d200cc1650c6e18f436686d502b6177c02f8641009a151404181d10b5e14a400f8019020a03d407880690cd24dda02cc41b0045014e0378a56803b005409f805f0d76099c36b886b12460054102801d2576008c245812f21f1007602f828b02f21aec13386d710d6248c00a8205009a215431e86410c6e059400e8a7d1f2e1a0c34084f10f32193c2a2834b0bbe0744904824524d2139479a401d8d76099c36b886b12460054102848309160a3c02f804d003a00b402395b520a200ee2209288805b4354220827a803b017c31e8637003a43a486f86d500750056026805f051e18f431b8015005a4594835844725920cac36a801d055e00ee0d0809f093a005c058401d809a18dc00e81d127a500b600a82670dae21b4495886f1186219c474803f005a016434b848100a20cec01d405180be0a3c31e804d0c6e421c1658783016a456201dc475090213fc02f828f0c7a013431b805300a200ec36686ab12be4172028c04d00a1014e27a805301c215d44b94053869648ba028d0f1025e4ad201dc1650a160142016c015009a0a2c42a805f051e18f4320863704ce059401680bf007613c427992db00a32034042403ba0e61b5c43788c314fa3c9422383bb08ea43fc968801d03424b0200ac2670dae21b4495886f107e017c147804d0c6e046c53e801500a21204244847500760eec96890ff2582127407380a90ace07c404a403b88ea120401d8053247e491492580e71159014e488858112e5014636b886d125621bc41f8867111600fc8358fa325be494405789110eaa25ccb06962701fe0a5c10387f5028a014200ac2670dae21b4495886f107e219c474803f009a0a2c42a805f0c7a18dc04c880d00ee005496f805325a901de0b2811913561a9c041401584ce013402f811b14fa11d42448641013200540e8880d023a0a2c147863701020ad42d780950076419403b8b20812b0eec96088b30149005604c8267009a017c08d8a7d023a1b5c437883f05162154147863d0c6e0054240848908ea025404080a107764b4496080b59486127436a80a9016314b410a40a18076143c83281a3088253ac0e88437253502564d586a701290056195906b25be111c4ab92c9002a4b5204cc11d012f18f431b805f0a3626ac3538701023219040b2880d0a6e29d43be80f506d6063204ac165265603f44068082811b059435d87890e2a193c162405b80be016c044c34d03b5021e0b288270a1204dcab3808280b7190402d4085821e020a03dc1d1126d00ee01d807a8107066c111817d134614a44d34081a132421c87f92e321e201ee4d8886f107e219c47484ad094e15e49984079901a0ad2035d06508824a6a034c6410c7a5362033c61d0045018e02686370bf218746a080bf0daa05349f4405f901a169c0a8805d8c8202fa02dc80d049101662f88fce80af09d413791008003000403c405180020142022c00123dd01060008820807b06fc05d40398016362417882b6806b43ac35e90ec8067050c2a686c90176059431a808680574aec9598ee9229900562938a42800b17e40a685de800714b404f40018002169c0024001802a00ac00180010bf218543af86430b6e17442d482b4802b005401580030c2a00042db82670bf21d7c321804d0ada00141f88065056a295c40184f109e60402002c02b000600042fc86150ebe05940028033006a1df498480d4806b00ac00180010bf218543af86430b6e1b3436a8165024614b429b825a802b00ac00180010bf218543af86430b6e0a2c02684bd1daa169c09f8eca800700040158003045a00547b180351d7a0d5c04a8f371d2200f40224035800608b40228003005608b401a80391ead00d6001802b045a00547b184870002067c45e88e9024e018c74883471e41) (ReplayFast.packedGroup 6 0x1d7c00f81370c22174c01785cf043201bc0ee806b004a0e6410b937f12da12dc01b880d0b5a001c019806280df145c09b824680d7007c30885d30ebe00bc2e7821903fe4bdc0f085228097012c03e80048097012c2fb81530009012e0a1806f274a1a4c4028e4300961ef4035404b8d2601bc402804b0036563c0df83dd01ea00143ac80db02a501be3498e43100a1f0c0a194ab00d716cc0fa829e80d342940598a9080c7023c01140138d7a004a02fd51b0099004e032800f801e0ddc002400f800a0e3c02f8137046201a49d28cef0416201466980051a321ff4031877b071a2ee40a2841d1a1642ec08f8ed1019e1c14421884b04821f1c44b894b2cca038c18e800f00260efa031c05f026e01a49d28cef0282018a034c0050d720f1c031ccd3000a0e3c1c680211552346202fccd3000a0114677838f071a008468c8bb90c46018c10b8005071a2ee41c78d1900420114677806919a601ac02f881e80d74f2c001896c80d3001435c80611772083c68d87f900c616646858cd3000a002c1c780211a321cc41838707017a207c08e824b12860f1c02f806d112e53f4b328241063a0a4403892ef0491018e0228cd300c22ee40028cef02060e3c010881f1a3101861c6800480bf10240a08cdf026e0f3468d404789360d340b5401983161f5400c401782e605a40bf40038272000c09985450266000c02380d303c20dec1b84003827201a40998003039a4e940de833b00c60bd41a7813706a6073c1bb81e10a5e14ac0ab80170d0e099479e8060802f04cc001834f002e017a034c1cd274a14e419d801b037a0714099839b058205640dc80a30825018e0e693a5008e073400d81bd038a21440768155014e4fe402f40618d1e009c3c889950126284a02fc04703c258ac0ff829e805300a412a884680bb1da4029864b070e4c4402dc0c90999014e0008004806300c403f404b80361f72021c03b1652031c57b4009801209c416982cf2079004e33095fb0551003e005800d108e043454f400d82f2011400280650026003c006811d06ee104c1c7823100861894000895d00ae0144029926b264602e2021c0050016012c021829104820174002838f06ee01144ae805b00a1017640682b680b701140328013001e003408e812d0826015c14480ce807f00fc528405982ca003caec891880a301940288b1680af0194afe8bb880ab0e3c00240538ffa1fec677405199960c54669404d8002103a022c38700090106a7b88a6807b16ac076403b818603141184007800e2f64388885c807300fc534402f8b9a1714017401d803a2f4a01bd3ad022500ce0118065097500be32480010c8500b6032954c804b185400fc037000216da002c005071600b400f802506260014032838915a100b600f8025062600149d286bb00ca05843fd862d07da0dd41188b17040e05745f591e0804b00149d2801f0d76019463e802518fe00bc045802d18ea1c1c1a6864b0ea22fac838402d80ca00bc00f8c7d0ff61aec5cf8afb041a31f429b875117d64ca463b402589c2001200fc005071200949d2801f005a071a00fc005003e01940128c6b18f60e245cf8afb101e002c63f803318fa0adc3fa8625264900ce032801f000a31ec1778c6907122e7c57d87690a7e14e4a5e8c7518ee03cc639402d80ca007c63d8165000a002c1718203074500961ba8004803f001400f83e1274a001200fc00500ca007ca808230803f00b400283890716019417780250072007c0198b28807301946b14025a74a203c0e881e72979007e1038005101e4e941a482ef043a0e240328033162a2c6458f80dd0312007c5f59172803f019458a83ff040e022c0058b210696047c022801f004a051ca1e8233279e04c47f78b2300c206142a54033840e0014177806505f201d465e8cb701be0fec0c48033028a0dd465a402d80ca00b45dc802f87120012016c065164e082466f8189000a0bec03a802f295e340c06f806519be0fec016803380824cf2017c2fb000a002c01782e905d64f249d2878d04ba1332017d4d105f500b60a2837519a50016005816519023624016802f05e200e4019959d000a1b4401d4005800a034430b877b2b0900ee09b84cb0b4e05ac06a8467055d00e601c802e806700bc1788d8902ca002c10182b6805f0164088853f00b200bc2a08110805f0194088802d1b1200bc57d8c7d173e132c29b8c7303c631da017c06517d60444017863100661fd401d8b1b175e5804467403b8fea18c4032830f15a2083c994960a8067019406c8cf2805f0194626830f19e100b66c48a2d00663624640802d005e0e0a016cf3d006636240168c808067362464081650016209431d8635007a530a017c68b02764fd45c386fe805b4fec4d9402ba14a008a012c0571faa09a47eb401f85e6026a00ec447144d00660a38426802f000414840158ed2202401987a080133f447de82d11f85000e0048e188003019400a800100be013400180230c3a02240b340038046000419e8015002e017c145828f0c7a1904026863704ce059430e80631a8202fc36a80050422000c00c834d070e4bd4699832f018100660f4813704620064017844100490066243848b011a425200ac0010c82099c0328015003229f427880bf00b5006600c801500020cf403280b7009a017402d89ad04ce13c400085090dae))) (q (ReplayFast.packedGroup 5 0x2469083c707d20fbc011806504620044000804f007628745928ad11632047c1d693fd1652214c427853911ee23fc00c8b2280231314007400980aa1ddc09b80d5006a00240218387004642947018a2100b1002601487b10fce018409b80d50b2e00d440280090a9e0884015400980e200240458a1106ee501a004c05500e23004010801101aa002400784c500290026004844b0081004606a8001054a013c008800f0c560092014c13700a5006e2c687c1007a11a40028387005203bc0174015802a006a007c015001d00c600a803080a30054028405f802a0c9202dc015152100de00a803680b3005414f4057802a2572026c0152621012600a8b2c808f00545ab4043802a192a01fc015099900f605693a500530054701829e802f00a4a0780168053012c1a580150056002c002800d274a57e401e810d013a02cc014403d802a4e94015807326222a42019c0150065006e00784c91639005e00b801a806b012c02340178266005a018c06100ad00beafc8015800a002c025805e8023010c01140038096000c00a804d0009000e00280d5005e00c400887e316e601940e081d3000607241e3803525d201644ae805701a601241bb8051103e00de1498b1a806b2dccafc40318ece00be5b9806501aa074c00181c912a6002cafc800f00b200442d995e901a6015c02e804904a60a440288241071e11344ae402982ca00a200fc165047d006e00185928003006c8778001000e152200dc0631f921c140258021212617d400d801f089243ac018886f10da230c495823708824e1c30e90d10122266c30a805b2aa21d1c017957f007900c601090930bea00c200fc505069641fa00dc7050002012c87686bb004200fc84990c3003e004c329865509fe114c86e90ad061643a2009d365003e21b42df826c8003012c876801300960014133803521de0084849828f1f921da400d834b00d241fc2828000806b00d4011869303e61ef4158403580ca003c01b8887006900de0038816803743b48618799054a00fc849936510d6248c14e90dd0bea21b44958a8d21ce21bc41f88671116006c033800b0a0e2f9485c80af006e41fc856800d021e241c059802880d343bc025909300ce00ac1a5907f08821124868812b0122439a031c005009643b41478013802643aa02dd0ef21ce114c3864001809600144b3828500020e1c852806918822cea00fc2d10f32007a01bc655006d004e36d8012806f0ae41864025a59e4b1427e9156803f17bc1ea400981aa0022003c34d004a007c30885d30ebe00bc2e78219006e001c406804b0db9001e003805381aa019a01bd3a5003e185c029805a804b) (q (ReplayFast.packedGroup 4 0x1941e38377071a0e3c1c3822f00210006002800b00260a14a5a8387067a0cdc000861511660022000c05d050a52d41c3804b002e00cc00e847b20ba00043cc805e802700141178017052209041c3800b04a60194001400b800a0e3c1c38377071a0cec19e831d0016006400b822f05020a6a005c33d066e012c18e838d06ee0e1c1c7822f002e0cec01c801b002e08bc14089950d1e009c00586bd0025006e1c7838706ee0e3418e80198c4a002e0168aad009206cc09e80468013002c00440178302001403283870ee6272c036800f801e00c402b8051006e18ac3a54015800a005400b806507262ea200bc0150716019400780171989005600a8409005d005e58a800508560df465a401580ca32e2008c0570062014440f8036801b0044022802f001601840028021001a01941bb800304820a0c148401180ba005a001c005071e003c0288057089a00c2000c0010b4e018402a80110a8a000401f800300961f3439288050f96007c0028387000e00644b140038096006ca77804d000200fc00180150045006e40283ef069a49e4ab980090156016a00cc257005d00566a0849d146d004639385970002201402587cd0e0614dc01f8ab907de00ba004c2eb005d000602580290002006c09b80d500550006030813701aa00a42cb856d006a) (ReplayFast.packedGroup 2 0x22800500c200840068003050a0a3c004800b000e01749e98000800700840328377071e000c1208af5001d003616b802e801752d400a4001800210f2003c0eb00290006002800d001608bc032800100e2001c00b8377070e0a4412080028017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38070 : (runProg 6 (evenMask 217) (s38070,get4 s38070 0) p38070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h72 h86 h88 h90 h92 h98 h100 h102 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s38070 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3291 127),Z6762,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4222,Z7422,(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5055,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2576 113),Z5931,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z181,Z3521,Z6895,Z181⟩,⟨Z1000,Z4550,Z7730,Z1000⟩,⟨(R u34 Z1935 34),Z5210,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2776,Z6106,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z415 1),Z3735,Z7037,(R u1 Z415 1)⟩,⟨(R u24 Z1192 24),(R Z4772 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u34 Z2154 34),(R Z5392 u86 86),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u113 Z2958 113),Z6298,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R Z3992 u72 72),Z7194,(R u108 (R u92 Z611 92) 108)⟩,⟨(R u92 Z1428 92),(R Z4891 u72 72),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2368,Z5725,Z2368,Z2368⟩,⟨(R u127 Z3164 127),Z6638,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z6792,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4288 u86 86),Z7484,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z5082 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z5985,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z218,Z3591,Z6925,Z218⟩,⟨Z1048,Z4628,Z7792,Z1048⟩,⟨Z2007,Z5265,Z2007,Z2007⟩,⟨(R u63 Z2815 63),Z6155,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z474,Z3810,Z7079,Z474⟩,⟨Z1248,(R (R Z4792 u72 72) u86 86),Z1248,Z1248⟩,⟨(R Z2211 u44 44),Z5436,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z3007 90),Z6415,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z669,(R Z4048 u72 72),Z7246,Z669⟩,⟨Z1454,Z4922,Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5752,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z6691,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,Z6848,(R u65 Z62 65)⟩,⟨Z917,Z4360,Z7611,Z917⟩,⟨(R u36 (R u34 Z1822 34) 36),Z5142,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨Z2691,Z6027,Z2691,Z2691⟩⟩,⟨⟨Z261,Z3637,Z6984,Z261⟩,⟨Z1086,Z4701,Z7817,Z1086⟩,⟨(R u36 Z2037 36),(R Z5321 u86 86),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u24 Z2875 24),Z6206,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z513 15),Z3854,Z7141,(R u15 Z513 15)⟩,⟨(R u90 Z1320 90),(R Z4812 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z5506,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u127 Z3062 127),Z6510,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z705,Z4110,Z7281,Z705⟩,⟨Z1496,Z4959,Z1496,Z1496⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5809 u102 102),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3222,Z6718,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,Z6870,(R u65 Z126 65)⟩,⟨Z966,Z4488,Z7702,Z966⟩,⟨(R Z1897 u33 33),Z5178,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2733 113),Z6071,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3682,Z7013,(R u15 Z314 15)⟩,⟨Z1168,(R Z4749 u72 72),Z7852,Z1168⟩,⟨Z2112,(R Z5361 u86 86),Z2112,Z2112⟩,⟨(R Z2911 u88 88),Z6258,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z576,Z3881,Z7162,Z576⟩,⟨Z1355,(R (R Z4869 u72 72) u102 102),Z1355,Z1355⟩,⟨Z2341,(R Z5678 u102 102),Z2341,Z2341⟩,⟨(R u92 Z3112 92),Z6594,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4154 u102 102),Z7363,(R u15 Z726 15)⟩,⟨(R u90 Z1527 90),(R Z5023 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2541,Z5845,Z2541,Z2541⟩,⟨(R u127 Z3249 127),Z6740,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3295 127),Z6768,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4244,Z7440,(R u15 Z760 15)⟩,⟨Z1606,Z5062,Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z5951,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3547,Z6900,(R Z191 u100 100)⟩,⟨(R u92 Z1010 92),(R Z4594 u102 102),Z7772,(R u92 Z1010 92)⟩,⟨(R u34 Z1942 34),Z5215,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2781,Z6118,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3742,Z7044,(R u65 Z434 65)⟩,⟨(R u24 Z1196 24),(R Z4777 u72 72),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 Z2165 108),(R Z5398 u86 86),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2986,Z6322,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4014 u72 72) u102 102),Z7200,(R u15 Z621 15)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z4896 u72 72),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2373,Z5731,Z2373,Z2373⟩,⟨Z3177,Z6647,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,Z6814,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4310 u86 86),Z7579,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1773 36),Z5091,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2663 36),Z5995,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3598,Z6937,(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),Z4648,Z7796,(R Z1071 u86 86)⟩,⟨Z2016,(R Z5284 u102 102),Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z6163,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3817,Z7099,(R Z484 u26 26)⟩,⟨(R u90 Z1262 90),(R (R Z4797 u72 72) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2218 108),Z5452,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3011 90),Z6426,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z683,(R Z4058 u86 86),Z7259,Z683⟩,⟨Z1466,(R Z4937 u86 86),Z1466,Z1466⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z5794 u102 102),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3209,Z6697,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3436,Z6853,(R u65 Z67 65)⟩,⟨Z937,Z4368,Z7620,Z937⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z5157 u102 102),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R Z2697 u100 100),Z6035,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z268,Z3644,Z6989,Z268⟩,⟨(R u24 Z1090 24),Z4728,Z7828,(R u24 Z1090 24)⟩,⟨(R u36 Z2049 36),(R Z5340 u86 86),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2886,Z6218,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z531 15),Z3861,Z7145,(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z4843 u72 72),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2300,Z5601,Z2300,Z2300⟩,⟨(R Z3092 u44 44),Z6526,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z711,Z4122,Z7290,Z711⟩,⟨Z1502,Z4999,Z1502,Z1502⟩,⟨(R u113 Z2528 113),(R Z5816 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3226,Z6724,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,Z6878,(R u65 Z130 65)⟩,⟨(R u24 Z971 24),Z4522,Z7708,(R u24 Z971 24)⟩,⟨(R Z1919 u102 102),(R Z5193 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),Z6079,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3697,Z7018,(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R Z4753 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2131,(R Z5366 u86 86),Z2131,Z2131⟩,⟨(R u49 Z2921 49),Z6266,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u92 Z594 92),Z3885,Z7170,(R u92 Z594 92)⟩,⟨(R u92 Z1369 92),(R (R Z4874 u72 72) u102 102),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2345 u111 111),Z5693,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6603,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u15 Z734 15),Z4168,Z7375,(R u15 Z734 15)⟩,⟨(R u90 Z1533 90),(R Z5028 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2545 49),Z5856,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),Z6745,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u112 Z3300 112) 127),Z6778,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4262 u86 86),Z7457,(R u15 Z766 15)⟩,⟨(R u92 Z1645 92),Z5072,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2621 113),Z5959,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3559,Z6909,(R u1 Z195 1)⟩,⟨(R Z1019 u88 88),(R Z4602 u102 102),Z7779,(R Z1019 u88 88)⟩,⟨Z1980,Z5244,Z1980,Z1980⟩,⟨(R (R Z2802 u86 86) u102 102),Z6135,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,Z7050,(R u65 Z446 65)⟩,⟨(R u24 Z1200 24),(R Z4782 u72 72),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2172,(R Z5405 u86 86),Z2172,Z2172⟩,⟨Z2992,Z6335,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),(R Z4024 u72 72),Z7225,(R u79 Z646 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z4905 u86 86),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2380,Z5737,Z2380,Z2380⟩,⟨Z3186,Z6659,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,Z6830,(R u1 Z38 1)⟩,⟨(R Z885 u26 26),Z4324,Z7597,(R Z885 u26 26)⟩,⟨Z1810,(R Z5129 u102 102),Z1810,Z1810⟩,⟨(R u36 Z2667 36),Z6006,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z6943,(R u65 Z238 65)⟩,⟨(R u24 Z1077 24),Z4668,Z7802,(R u24 Z1077 24)⟩,⟨(R Z2025 u111 111),Z5310,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z2847 127),Z6171,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3829,Z7106,(R u90 Z495 90)⟩,⟨Z1274,(R Z4802 u72 72),Z1274,Z1274⟩,⟨(R u108 Z2225 108),Z5458,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3025 63),Z6442,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z691,Z4078,Z7268,Z691⟩,⟨Z1481,(R (R Z4943 u86 86) u102 102),Z1481,Z1481⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z5799 u102 102),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3213,Z6703,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z6859,(R u1 Z89 1)⟩,⟨Z941,(R Z4436 u102 102),Z7628,Z941⟩,⟨Z1873,(R Z5163 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2701 49),Z6043,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3654,Z7002,(R (R Z295 u72 72) u102 102)⟩,⟨Z1094,(R (R Z4735 u72 72) u86 86),Z7832,Z1094⟩,⟨Z2084,(R Z5346 u86 86),Z2084,Z2084⟩,⟨Z2897,Z6225,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z545 79),Z3868,Z7150,(R u79 Z545 79)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z4851 u72 72),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2326,Z5640,Z2326,Z2326⟩,⟨(R (R Z3097 u28 28) u44 44),Z6571,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z716,Z4130,Z7305,Z716⟩,⟨Z1509,Z5005,Z1509,Z1509⟩,⟨(R u113 Z2532 113),Z5826,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3233 63),Z6729,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3496,Z6882,(R u36 Z150 36)⟩,⟨(R u24 Z977 24),Z4530,Z7716,(R u24 Z977 24)⟩,⟨(R u34 Z1925 34),(R (R Z5199 u86 86) u102 102),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2756,Z6091,Z2756,Z2756⟩⟩,⟨⟨(R Z349 u72 72),Z3704,Z7025,(R Z349 u72 72)⟩,⟨(R u24 Z1184 24),(R Z4761 u72 72),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2136,(R Z5371 u86 86),Z2136,Z2136⟩,⟨(R u113 Z2940 113),Z6278,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R Z3978 u72 72),Z7180,(R u108 (R u92 Z601 92) 108)⟩,⟨(R u92 Z1377 92),(R Z4880 u72 72),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2354,Z5707,Z2354,Z2354⟩,⟨(R u63 Z3128 63),Z6618,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4188,Z7382,(R u79 Z742 79)⟩,⟨Z1542,Z5037,Z1542,Z1542⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5867,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3261 127),Z6749,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,Z6786,(R u65 Z25 65)⟩,⟨(R u79 Z790 79),(R (R Z4278 u86 86) u102 102),Z7467,(R u79 Z790 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5077 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z5966,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3575,Z6915,(R u1 Z207 1)⟩,⟨Z1038,(R Z4614 u102 102),Z7784,Z1038⟩,⟨Z2001,Z5257,Z2001,Z2001⟩,⟨Z2806,Z6143,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z452 65),Z3771,Z7065,(R u65 Z452 65)⟩,⟨(R u24 Z1205 24),(R (R Z4787 u72 72) u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2181,(R Z5415 u86 86),Z2181,Z2181⟩,⟨(R u90 Z3001 90),Z6346,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4038 u72 72),Z7241,(R u79 Z657 79)⟩,⟨(R u92 Z1440 92),Z4914,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u112 Z2387 112),Z5742,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3195,Z6667,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3412,Z6835,(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z889 u26 26),(R Z4336 u102 102),Z7603,(R Z889 u26 26)⟩,⟨(R Z1815 u100 100),Z5136,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2682,Z6019,Z2682,Z2682⟩⟩,⟨⟨Z251,Z3619,Z6964,Z251⟩,⟨Z1081,Z4688,Z7813,Z1081⟩,⟨Z2030,(R Z5316 u86 86),Z2030,Z2030⟩,⟨Z2855,Z6190,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z504 90),Z3842,Z7127,(R u90 Z504 90)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z4807 u72 72),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5463,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3049 127),Z6502,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z696,Z4092,Z7275,Z696⟩,⟨Z1492,(R Z4949 u86 86),Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R Z5804 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3217,Z6711,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,Z6865,(R u65 Z115 65)⟩,⟨Z961,Z4472,Z7632,Z961⟩,⟨(R Z1892 u33 33),Z5167,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2719 49),Z6059,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3666,Z7007,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1130 24),(R Z4744 u72 72),Z7841,(R u24 Z1130 24)⟩,⟨(R Z2105 u33 33),(R Z5352 u86 86),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2907 u88 88),Z6231,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),Z3876,Z7156,(R u79 Z557 79)⟩,⟨(R u90 Z1333 90),(R Z4856 u72 72),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2331,Z5660,Z2331,Z2331⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6586,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z720,Z4142,Z7344,Z720⟩,⟨Z1516,Z5010,Z1516,Z1516⟩,⟨(R u113 Z2536 113),Z5835,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),Z6733,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3503,Z6888,(R u36 Z160 36)⟩,⟨Z986,Z4541,Z7722,Z986⟩,⟨(R u34 Z1931 34),(R Z5203 u86 86),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2769,Z6098,Z2769,Z2769⟩⟩,⟨⟨(R u24 Z372 24),Z3721,Z7033,(R u24 Z372 24)⟩,⟨(R u24 Z1188 24),(R Z4767 u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u34 Z2144 34),(R (R Z5388 u86 86) u102 102),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2952 113),Z6286,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),(R (R Z3985 u72 72) u86 86),Z7186,(R u108 (R u92 Z607 92) 108)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z4886 u72 72),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2358,(R Z5720 u102 102),Z2358,Z2358⟩,⟨(R u127 Z3153 127),Z6626,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4204,Z7395,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5048,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z5891,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),Z6756,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3292 127),Z6763,(R u1 Z5 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4224,Z7435,(R (R u79 Z757 79) u111 111)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5057 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2593 u98 98),Z5939,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z188 u72 72),Z3524,Z6897,(R Z188 u72 72)⟩,⟨(R u92 Z1004 92),Z4552,Z7731,(R u92 Z1004 92)⟩,⟨(R u34 Z1936 34),Z5211,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2777,Z6107,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z423 1),Z3737,Z7038,(R u1 Z423 1)⟩,⟨(R u24 Z1193 24),(R Z4773 u72 72),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2155,(R Z5394 u86 86),Z2155,Z2155⟩,⟨Z2961,Z6306,Z2961,Z2961⟩⟩,⟨⟨Z618,(R Z4002 u72 72),Z7195,Z618⟩,⟨(R u92 Z1429 92),(R Z4892 u72 72),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2369 u48 48),Z5726,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3165 127),Z6639,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,Z6807,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4294 u86 86),Z7485,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1770 36),(R Z5083 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2645,Z5986,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3593,Z6930,(R u65 Z221 65)⟩,⟨Z1063,Z4632,Z7793,Z1063⟩,⟨Z2009,Z5267,Z2009,Z2009⟩,⟨(R u63 Z2821 63),Z6158,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3813,Z7080,(R Z480 u26 26)⟩,⟨(R Z1256 u26 26),(R (R Z4793 u72 72) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2212 u44 44),Z5440,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3008,Z6418,Z3008,Z3008⟩⟩,⟨⟨Z671,Z4050,Z7247,Z671⟩,⟨Z1457,Z4926,Z1457,Z1457⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5789 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z6693,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,Z6849,(R u65 Z63 65)⟩,⟨Z922,Z4362,Z7615,Z922⟩,⟨(R u36 Z1828 36),Z5145,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2694 u100 100),Z6030,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z262,Z3639,Z6985,Z262⟩,⟨(R u24 Z1087 24),Z4704,Z7819,(R u24 Z1087 24)⟩,⟨Z2040,(R Z5324 u86 86),Z2040,Z2040⟩,⟨(R u24 Z2877 24),Z6207,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u15 Z517 15),Z3858,Z7142,(R u15 Z517 15)⟩,⟨(R u90 Z1321 90),(R Z4827 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z5587,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u127 Z3063 127),Z6518,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z706,Z4112,Z7287,Z706⟩,⟨Z1497,Z4991,Z1497,Z1497⟩,⟨(R u113 Z2525 113),(R Z5810 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3223,Z6720,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z6871,(R u65 Z127 65)⟩,⟨Z967,Z4496,Z7703,Z967⟩,⟨Z1911,Z5180,Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6074,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3683,Z7014,(R u15 Z317 15)⟩,⟨Z1171,(R Z4750 u72 72),Z1171,Z1171⟩,⟨Z2115,(R Z5362 u86 86),Z2115,Z2115⟩,⟨Z2912,Z6259,Z2912,Z2912⟩⟩,⟨⟨(R Z587 u44 44),Z3882,Z7167,(R Z587 u44 44)⟩,⟨Z1356,(R (R Z4870 u72 72) u102 102),Z1356,Z1356⟩,⟨(R Z2342 u111 111),Z5688,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6595,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4156 u102 102),Z7366,(R u15 Z728 15)⟩,⟨Z1529,(R Z5024 u102 102),Z1529,Z1529⟩,⟨(R u49 Z2542 49),Z5846,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),Z6741,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u127 (R u112 Z3296 112) 127),Z6775,(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z761 15),Z4248,Z7441,(R u15 Z761 15)⟩,⟨(R u24 Z1621 24),(R Z5064 u102 102),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u49 Z2607 49),Z5954,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3553,Z6902,(R (R Z192 u72 72) u100 100)⟩,⟨(R u92 Z1011 92),(R Z4596 u102 102),Z7773,(R u92 Z1011 92)⟩,⟨(R u34 Z1943 34),Z5219,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2790,Z6126,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3745,Z7046,(R u65 Z437 65)⟩,⟨(R u24 Z1197 24),(R Z4778 u72 72),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 Z2166 108),(R Z5400 u86 86),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2987 u26 26),Z6323,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4016 u72 72) u102 102),Z7201,(R u15 Z622 15)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4901 u72 72),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u112 Z2375 112),Z5733,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3182,Z6649,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z6815,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4318,Z7584,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1774 36),Z5116,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2664 36),Z5999,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3601,Z6938,(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),Z4652,Z7799,(R Z1072 u86 86)⟩,⟨Z2019,Z5287,Z2019,Z2019⟩,⟨(R u127 Z2840 127),Z6166,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3823,Z7101,(R Z485 u26 26)⟩,⟨(R u90 Z1264 90),(R (R Z4798 u72 72) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2219 108),(R Z5455 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3012,Z6434,Z3012,Z3012⟩⟩,⟨⟨Z688,(R Z4060 u86 86),Z7261,Z688⟩,⟨Z1470,(R Z4939 u86 86),Z1470,Z1470⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z5795 u102 102),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3210,Z6698,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,Z6854,(R u65 Z69 65)⟩,⟨Z938,Z4424,Z7621,Z938⟩,⟨(R u36 Z1837 36),(R Z5158 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2698 u100 100),Z6038,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z270,Z3645,Z6990,Z270⟩,⟨(R u24 Z1091 24),Z4732,Z7829,(R u24 Z1091 24)⟩,⟨(R u112 Z2064 112),(R Z5341 u86 86),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2888,Z6219,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z539 79),Z3863,Z7146,(R u79 Z539 79)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z4847 u72 72),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2318,Z5605,Z2318,Z2318⟩,⟨(R (R Z3094 u28 28) u44 44),Z6527,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z712,Z4124,Z7291,Z712⟩,⟨Z1503,Z5001,Z1503,Z1503⟩,⟨(R u113 Z2529 113),Z5817,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3227,Z6725,Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z139,Z3491,Z6879,Z139⟩,⟨Z973,Z4524,Z7709,Z973⟩,⟨(R Z1920 u102 102),(R Z5195 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6086,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3699,Z7019,(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R Z4756 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2133,(R Z5367 u86 86),Z2133,Z2133⟩,⟨(R u49 Z2927 49),Z6267,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u108 Z595 108),Z3886,Z7171,(R u108 Z595 108)⟩,⟨(R u92 Z1371 92),(R (R Z4875 u72 72) u102 102),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2347 u111 111),Z5697,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3124,Z6607,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z735 15),Z4172,Z7379,(R u15 Z735 15)⟩,⟨Z1536,Z5030,Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z5860,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3256 127),Z6746,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z6782,(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R Z4266 u86 86),Z7458,(R u79 Z785 79)⟩,⟨(R Z1656 u88 88),(R Z5073 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),Z5961,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3560,Z6910,(R u1 Z200 1)⟩,⟨Z1023,(R Z4604 u102 102),Z7780,Z1023⟩,⟨Z1989,Z5247,Z1989,Z1989⟩,⟨(R (R Z2803 u86 86) u102 102),Z6138,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3763,Z7051,(R u65 Z447 65)⟩,⟨(R u24 Z1201 24),(R Z4783 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2174 108),(R Z5406 u86 86),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z2995 90),Z6338,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4026 u72 72),Z7226,(R u79 Z647 79)⟩,⟨(R u92 Z1437 92),Z4909,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2381,Z5738,Z2381,Z2381⟩,⟨Z3188,Z6662,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3394,Z6831,(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z886 u26 26),Z4326,Z7598,(R Z886 u26 26)⟩,⟨(R Z1812 u100 100),Z5131,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2669,Z6007,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z6944,(R u65 Z239 65)⟩,⟨(R u24 Z1078 24),Z4672,Z7804,(R u24 Z1078 24)⟩,⟨(R Z2027 u111 111),Z5311,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z2849 127),Z6174,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3830,Z7119,(R u90 Z497 90)⟩,⟨Z1280,(R (R Z4804 u72 72) u102 102),Z1280,Z1280⟩,⟨Z2229,Z5459,Z2229,Z2229⟩,⟨(R u63 Z3036 63),Z6446,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z692,Z4080,Z7269,Z692⟩,⟨Z1482,(R Z4944 u86 86),Z1482,Z1482⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z5800 u102 102),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3214,Z6706,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,Z6860,(R u1 Z91 1)⟩,⟨Z948,Z4444,Z7629,Z948⟩,⟨Z1879,(R Z5164 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2706 49),Z6050,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3661,Z7003,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1095,(R Z4736 u72 72),Z7837,Z1095⟩,⟨Z2095,(R Z5349 u86 86),Z2095,Z2095⟩,⟨Z2899,Z6226,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z550 79),Z3873,Z7151,(R u79 Z550 79)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4852 u72 72),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2327,Z5645,Z2327,Z2327⟩,⟨Z3099,Z6575,Z3099,Z3099⟩⟩,⟨⟨Z717,Z4132,Z7323,Z717⟩,⟨Z1510,Z5006,Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z5827,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3235 63),Z6730,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3498,Z6883,(R u36 Z157 36)⟩,⟨Z980,Z4532,Z7719,Z980⟩,⟨Z1927,(R Z5200 u86 86),Z1927,Z1927⟩,⟨Z2761,Z6093,Z2761,Z2761⟩⟩,⟨⟨(R u24 Z359 24),Z3706,Z7026,(R u24 Z359 24)⟩,⟨(R u24 Z1185 24),(R Z4762 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u34 Z2141 34),(R Z5372 u86 86),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2943 113),Z6279,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u92 Z603 92),(R Z3980 u72 72),Z7181,(R u92 Z603 92)⟩,⟨Z1393,(R Z4881 u72 72),Z1393,Z1393⟩,⟨Z2355,(R Z5717 u102 102),Z2355,Z2355⟩,⟨(R u63 Z3140 63),Z6619,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4190 u86 86),Z7384,(R u79 Z743 79)⟩,⟨(R u90 Z1545 90),Z5039,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2550 49),Z5875,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6751,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,Z6789,(R u65 Z26 65)⟩,⟨(R u112 (R u79 Z791 79) 112),(R (R Z4280 u86 86) u102 102),Z7470,(R u112 (R u79 Z791 79) 112)⟩,⟨(R u36 (R u34 Z1723 34) 36),(R (R Z5079 u86 86) u102 102),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u113 Z2633 113),Z5967,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3578,Z6916,(R u1 Z211 1)⟩,⟨Z1044,(R Z4616 u102 102),Z7785,Z1044⟩,⟨Z2002,(R Z5259 u102 102),Z2002,Z2002⟩,⟨(R u63 Z2808 63),Z6146,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z455,Z3773,Z7067,Z455⟩,⟨(R u24 Z1206 24),(R (R Z4788 u72 72) u86 86),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2187 u98 98),(R Z5416 u86 86),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3002,Z6347,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z658 79),(R Z4040 u72 72),Z7242,(R u79 Z658 79)⟩,⟨(R u92 Z1445 92),Z4918,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u112 Z2390 112),Z5744,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3196,Z6670,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,Z6836,(R u1 Z43 1)⟩,⟨(R u90 Z904 90),Z4340,Z7604,(R u90 Z904 90)⟩,⟨Z1817,Z5137,Z1817,Z1817⟩,⟨Z2684,Z6022,Z2684,Z2684⟩⟩,⟨⟨Z256,Z3620,Z6969,Z256⟩,⟨Z1082,Z4692,Z7814,Z1082⟩,⟨(R u36 Z2031 36),(R (R Z5318 u86 86) u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2859,Z6198,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z505 90),Z3845,Z7137,(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4808 u72 72),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z5479 u102 102),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u127 Z3056 127),Z6503,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z697,Z4098,Z7276,Z697⟩,⟨Z1493,(R Z4950 u86 86),Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R Z5805 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3218,Z6713,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,Z6866,(R u65 Z116 65)⟩,⟨Z962,(R Z4478 u102 102),Z7698,Z962⟩,⟨(R Z1893 u33 33),Z5169,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2727 113),Z6066,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z300,Z3668,Z7008,Z300⟩,⟨(R u24 Z1133 24),(R Z4745 u72 72),Z7842,(R u24 Z1133 24)⟩,⟨(R Z2107 u33 33),(R (R Z5354 u86 86) u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2908 u88 88),Z6234,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z562,Z3878,Z7157,Z562⟩,⟨(R u90 Z1334 90),(R Z4857 u72 72),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2338,Z5661,Z2338,Z2338⟩,⟨Z3108,Z6587,Z3108,Z3108⟩⟩,⟨⟨Z721,Z4144,Z7345,Z721⟩,⟨Z1520,Z5011,Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z5838,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3242 63),Z6735,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3505,Z6890,(R u36 Z161 36)⟩,⟨(R u24 Z989 24),Z4542,Z7727,(R u24 Z989 24)⟩,⟨Z1932,(R Z5205 u86 86),Z1932,Z1932⟩,⟨Z2773,Z6099,Z2773,Z2773⟩⟩,⟨⟨Z375,Z3722,Z7034,Z375⟩,⟨(R u24 Z1189 24),(R (R Z4768 u72 72) u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u34 Z2145 34),(R (R Z5389 u86 86) u102 102),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2953 113),Z6287,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z3986 u72 72) u86 86),Z7187,(R u92 Z608 92)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z4887 u72 72),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2365,(R Z5722 u102 102),Z2365,Z2365⟩,⟨(R u127 Z3154 127),Z6627,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4208,Z7396,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5049,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2571 113),Z5895,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3269 63),Z6757,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R u112 Z3293 112) 127),Z6764,(R u1 Z8 1)⟩,⟨Z758,Z4230,Z7436,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5058,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z5943,Z2594,Z2594⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3525,Z6898,(R (R Z189 u72 72) u100 100)⟩,⟨(R u92 Z1005 92),(R Z4590 u102 102),Z7732,(R u92 Z1005 92)⟩,⟨(R u34 Z1937 34),(R Z5213 u102 102),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2778,Z6110,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z424 1),Z3739,Z7040,(R u1 Z424 1)⟩,⟨(R u24 Z1194 24),(R (R Z4775 u72 72) u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u34 Z2156 34),(R Z5395 u86 86),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2965,Z6307,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z619 15),(R Z4006 u72 72),Z7198,(R u15 Z619 15)⟩,⟨(R u92 Z1430 92),(R Z4893 u72 72),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2370 u48 48),Z5727,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3166 127),Z6643,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z6811,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4301 u86 86),Z7486,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1771 36),(R Z5085 u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2647,Z5987,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3595,Z6931,(R u65 Z225 65)⟩,⟨Z1064,Z4640,Z7794,Z1064⟩,⟨Z2010,(R Z5278 u102 102),Z2010,Z2010⟩,⟨(R u63 Z2826 63),Z6159,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3814,Z7081,(R Z482 u26 26)⟩,⟨(R Z1259 u26 26),(R (R Z4794 u72 72) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2214 u44 44),Z5443,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3009 90),Z6422,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z676,Z4052,Z7257,Z676⟩,⟨Z1464,Z4930,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5790 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3203,Z6694,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,Z6850,(R u65 Z64 65)⟩,⟨Z934,Z4364,Z7616,Z934⟩,⟨(R u36 (R u34 Z1830 34) 36),Z5146,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨Z2695,Z6031,Z2695,Z2695⟩⟩,⟨⟨Z263,Z3641,Z6986,Z263⟩,⟨(R u24 Z1088 24),Z4708,Z7820,(R u24 Z1088 24)⟩,⟨(R u36 Z2042 36),(R Z5325 u86 86),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u24 Z2878 24),Z6210,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z518 15),Z3859,Z7143,(R u15 Z518 15)⟩,⟨(R u90 Z1323 90),(R Z4835 u72 72),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5591,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3068,Z6519,Z3068,Z3068⟩⟩,⟨⟨Z708,Z4116,Z7288,Z708⟩,⟨Z1499,(R Z4993 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z5814 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3224,Z6722,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z6872,(R u65 Z128 65)⟩,⟨Z969,(R Z4518 u102 102),Z7704,Z969⟩,⟨Z1912,Z5182,Z1912,Z1912⟩,⟨(R u113 Z2739 113),Z6075,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3684,Z7015,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z4751 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R (R Z5364 u86 86) u102 102),Z2121,Z2121⟩,⟨(R u49 Z2914 49),Z6262,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3883,Z7168,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),(R (R Z4871 u72 72) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2343 u111 111),Z5691,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u108 Z3114 108),Z6599,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z730 15),Z4160,Z7368,(R u15 Z730 15)⟩,⟨Z1530,(R Z5026 u102 102),Z1530,Z1530⟩,⟨(R u49 Z2543 49),Z5854,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),Z6742,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u112 Z3298 112) 127),Z6776,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4254 u86 86),Z7442,(R u15 Z763 15)⟩,⟨(R Z1629 u28 28),Z5066,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2609 49),Z5955,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3555,Z6906,(R (R Z193 u72 72) u100 100)⟩,⟨Z1012,(R Z4598 u102 102),Z7775,Z1012⟩,⟨Z1977,Z5220,Z1977,Z1977⟩,⟨(R Z2800 u102 102),Z6127,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3746,Z7047,(R u65 Z440 65)⟩,⟨(R u24 Z1198 24),(R Z4779 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2168,(R Z5401 u86 86),Z2168,Z2168⟩,⟨(R Z2989 u26 26),Z6326,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4020 u72 72),Z7220,(R u15 Z634 15)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R Z4902 u72 72),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u112 Z2377 112),Z5735,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3183,Z6651,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,Z6816,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4320,Z7585,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1791 u33 33),Z5120,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2665,Z6002,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),Z3602,Z6939,(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),Z4656,Z7800,(R Z1074 u86 86)⟩,⟨Z2022,Z5289,Z2022,Z2022⟩,⟨(R u127 Z2841 127),Z6167,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3826,Z7103,(R u90 Z488 90)⟩,⟨(R u90 Z1267 90),(R Z4800 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2223 108),Z5456,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,Z6438,Z3018,Z3018⟩⟩,⟨⟨Z689,Z4062,Z7262,Z689⟩,⟨Z1471,(R Z4940 u86 86),Z1471,Z1471⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z5796 u102 102),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3211,Z6699,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3439,Z6855,(R Z87 u98 98)⟩,⟨Z939,Z4428,Z7622,Z939⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5159 u102 102),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2699 u100 100),Z6039,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z272,Z3651,Z6991,Z272⟩,⟨(R u24 Z1092 24),(R Z4733 u72 72),Z7830,(R u24 Z1092 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R Z5343 u86 86) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2891,Z6222,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z543 79),Z3864,Z7148,(R u79 Z543 79)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4848 u72 72),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2319,Z5607,Z2319,Z2319⟩,⟨(R (R Z3095 u28 28) u44 44),Z6530,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z714,(R Z4126 u86 86),Z7292,Z714⟩,⟨Z1504,(R Z5003 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z5818,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3228,Z6727,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z141,Z3493,Z6880,Z141⟩,⟨Z974,Z4526,Z7710,Z974⟩,⟨(R Z1922 u102 102),(R Z5196 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2750,Z6087,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z344 79),Z3701,Z7020,(R u79 Z344 79)⟩,⟨Z1181,(R Z4757 u72 72),Z1181,Z1181⟩,⟨Z2134,(R Z5368 u86 86),Z2134,Z2134⟩,⟨(R u49 Z2930 49),Z6270,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u92 Z599 92),Z3942,Z7172,(R u92 Z599 92)⟩,⟨(R u92 Z1375 92),(R Z4876 u72 72),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2348,Z5699,Z2348,Z2348⟩,⟨(R u63 Z3126 63),Z6614,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4180,Z7380,(R u15 Z737 15)⟩,⟨(R u90 Z1538 90),Z5031,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5861,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3257 127),Z6747,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,Z6784,(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z4270 u86 86),Z7459,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5075 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z5962,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3561,Z6913,(R u1 Z201 1)⟩,⟨Z1025,(R Z4610 u102 102),Z7781,Z1025⟩,⟨Z1996,Z5251,Z1996,Z1996⟩,⟨(R (R Z2804 u86 86) u102 102),Z6139,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3765,Z7052,(R u65 Z449 65)⟩,⟨(R u24 Z1202 24),(R (R Z4784 u72 72) u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2175 108),(R Z5407 u86 86),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2997,Z6339,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),(R Z4028 u72 72),Z7239,(R u79 Z648 79)⟩,⟨(R u92 Z1438 92),Z4910,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2384,Z5740,Z2384,Z2384⟩,⟨Z3190,Z6663,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,Z6832,(R u1 Z40 1)⟩,⟨Z887,Z4328,Z7601,Z887⟩,⟨(R Z1813 u100 100),Z5132,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2678,Z6015,Z2678,Z2678⟩⟩,⟨⟨Z244,Z3616,Z6945,Z244⟩,⟨(R u24 Z1079 24),Z4676,Z7806,(R u24 Z1079 24)⟩,⟨(R Z2028 u111 111),(R Z5314 u86 86),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z2850 127),Z6182,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3831,Z7125,(R u90 Z499 90)⟩,⟨Z1287,(R Z4805 u72 72),Z1287,Z1287⟩,⟨(R Z2241 u111 111),Z5461,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3037 63),Z6498,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z694,(R Z4086 u102 102),Z7270,Z694⟩,⟨Z1483,(R Z4945 u86 86),Z1483,Z1483⟩,⟨(R u49 Z2509 49),(R Z5801 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,Z6707,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,Z6861,(R u1 Z92 1)⟩,⟨Z949,Z4452,Z7630,Z949⟩,⟨Z1880,Z5165,Z1880,Z1880⟩,⟨(R u49 Z2707 49),Z6051,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3663,Z7005,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1096,(R Z4739 u72 72),Z7838,Z1096⟩,⟨Z2096,(R Z5350 u86 86),Z2096,Z2096⟩,⟨Z2902,Z6227,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z551 79),Z3874,Z7152,(R u79 Z551 79)⟩,⟨(R u90 Z1331 90),(R Z4853 u72 72),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2329,(R Z5654 u102 102),Z2329,Z2329⟩,⟨(R u108 Z3100 108),Z6578,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z718,Z4138,Z7328,Z718⟩,⟨Z1514,Z5007,Z1514,Z1514⟩,⟨(R u113 Z2534 113),Z5830,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3237 63),Z6731,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z158,Z3500,Z6884,Z158⟩,⟨(R u24 Z982 24),Z4534,Z7720,(R u24 Z982 24)⟩,⟨(R u34 Z1929 34),(R Z5201 u86 86),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2767,Z6094,Z2767,Z2767⟩⟩,⟨⟨(R u24 Z365 24),Z3716,Z7031,(R u24 Z365 24)⟩,⟨(R u24 Z1186 24),(R Z4765 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2142,(R (R Z5383 u86 86) u102 102),Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z6282,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 Z604 108),(R Z3982 u72 72),Z7184,(R u108 Z604 108)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4883 u72 72),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2356,(R Z5718 u102 102),Z2356,Z2356⟩,⟨(R u127 Z3151 127),Z6622,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4194,Z7392,(R u79 Z744 79)⟩,⟨(R Z1550 u86 86),Z5042,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5879,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u63 Z3265 63),Z6753,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,Z6790,(R u65 Z27 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4282 u86 86),Z7471,(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 (R u34 Z1724 34) 36),(R Z5080 u86 86),(R u36 (R u34 Z1724 34) 36),(R u36 (R u34 Z1724 34) 36)⟩,⟨(R u113 Z2634 113),Z5978,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3579,Z6921,(R u1 Z212 1)⟩,⟨Z1045,(R Z4620 u102 102),Z7786,Z1045⟩,⟨Z2004,Z5260,Z2004,Z2004⟩,⟨(R u63 Z2811 63),Z6147,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z459,Z3774,Z7069,Z459⟩,⟨Z1235,(R (R (R Z4790 u72 72) u86 86) u102 102),Z1235,Z1235⟩,⟨Z2189,(R Z5417 u86 86),Z2189,Z2189⟩,⟨(R u90 Z3004 90),Z6406,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4044 u72 72),Z7244,(R u79 Z659 79)⟩,⟨Z1447,Z4920,Z1447,Z1447⟩,⟨Z2393,Z5750,Z2393,Z2393⟩,⟨Z3197,Z6671,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3417,Z6837,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u90 Z905 90),Z4344,Z7609,(R u90 Z905 90)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z5139 u102 102),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨Z2686,Z6023,Z2686,Z2686⟩⟩,⟨⟨Z258,Z3632,Z6970,Z258⟩,⟨Z1083,Z4698,Z7815,Z1083⟩,⟨Z2034,(R Z5319 u86 86),Z2034,Z2034⟩,⟨(R u24 Z2872 24),Z6199,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z507,Z3847,Z7138,Z507⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4810 u72 72),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u108 Z2278 108),Z5491,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3057 127),Z6506,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z702,Z4100,Z7277,Z702⟩,⟨Z1494,(R Z4951 u86 86),Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R Z5806 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,Z6714,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,Z6867,(R u65 Z117 65)⟩,⟨Z964,(R Z4480 u102 102),Z7699,Z964⟩,⟨(R Z1894 u33 33),Z5176,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2731 113),Z6067,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3670,Z7009,(R u15 Z308 15)⟩,⟨(R u24 Z1135 24),(R Z4746 u72 72),Z7850,(R u24 Z1135 24)⟩,⟨(R Z2108 u33 33),(R Z5356 u86 86),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2909 u88 88),Z6242,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z565,Z3879,Z7159,Z565⟩,⟨(R u90 Z1339 90),(R Z4858 u72 72),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2339,Z5662,Z2339,Z2339⟩,⟨(R u108 Z3109 108),Z6590,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z722,Z4146,Z7346,Z722⟩,⟨(R Z1525 u26 26),(R Z5021 u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2538 113),Z5840,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),Z6737,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z162,Z3517,Z6893,Z162⟩,⟨(R u92 Z998 92),Z4544,Z7728,(R u92 Z998 92)⟩,⟨Z1933,(R Z5206 u86 86),Z1933,Z1933⟩,⟨Z2774,Z6102,Z2774,Z2774⟩⟩,⟨⟨Z406,Z3724,Z7035,Z406⟩,⟨(R u24 Z1190 24),(R Z4769 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2146,(R Z5390 u86 86),Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z6290,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z3988 u72 72) u86 86),Z7191,(R u108 Z609 108)⟩,⟨(R u92 Z1425 92),(R Z4888 u72 72),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2366,(R Z5723 u102 102),Z2366,Z2366⟩,⟨(R u127 Z3162 127),Z6630,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4210,Z7414,(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5050,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z5903,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),Z6760,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3294 127),Z6766,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4232,Z7437,(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5061,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z5947,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3546,Z6899,(R (R Z190 u72 72) u100 100)⟩,⟨Z1006,(R Z4592 u102 102),Z7770,Z1006⟩,⟨(R u34 Z1941 34),Z5214,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2779,Z6111,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z426 1),Z3741,Z7042,(R u1 Z426 1)⟩,⟨(R u24 Z1195 24),(R Z4776 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 Z2163 108),(R Z5396 u86 86),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2977,Z6318,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z620 15),(R Z4008 u72 72),Z7199,(R u15 Z620 15)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z4895 u72 72),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2372 u48 48),Z5729,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3175,Z6646,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3366,Z6812,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4306 u86 86),Z7487,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1772 36),(R Z5086 u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2655 36),Z5994,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,Z6935,(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),Z4644,Z7795,(R Z1070 u86 86)⟩,⟨Z2015,(R Z5282 u102 102),Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6162,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3816,Z7098,(R Z483 u26 26)⟩,⟨(R Z1260 u26 26),(R (R Z4796 u72 72) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2217 108),Z5447,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z3010 90),Z6423,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z677,Z4056,Z7258,Z677⟩,⟨Z1465,Z4934,Z1465,Z1465⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z5791 u102 102),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3208,Z6695,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,Z6852,(R u65 Z66 65)⟩,⟨Z935,Z4366,Z7617,Z935⟩,⟨(R u36 (R u34 Z1831 34) 36),Z5147,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R Z2696 u100 100),Z6034,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z267,Z3642,Z6988,Z267⟩,⟨(R u24 Z1089 24),Z4724,Z7822,(R u24 Z1089 24)⟩,⟨(R u36 Z2043 36),(R Z5326 u86 86),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2880,Z6211,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z519 15),Z3860,Z7144,(R u15 Z519 15)⟩,⟨(R u90 Z1324 90),(R Z4838 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,(R Z5599 u102 102),Z2295,Z2295⟩,⟨Z3071,Z6522,Z3071,Z3071⟩⟩,⟨⟨Z710,Z4120,Z7289,Z710⟩,⟨Z1500,Z4997,Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z5815 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3225,Z6723,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,Z6873,(R u65 Z129 65)⟩,⟨Z970,(R Z4520 u102 102),Z7705,Z970⟩,⟨(R Z1918 u102 102),Z5192,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6078,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3686,Z7016,(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R (R Z4752 u72 72) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2130,(R Z5365 u86 86),Z2130,Z2130⟩,⟨(R u49 Z2920 49),Z6263,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3884,Z7169,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1366 u28 28),(R (R Z4873 u72 72) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2344 u111 111),Z5692,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6602,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4164,Z7369,(R u15 Z731 15)⟩,⟨(R u90 Z1532 90),(R Z5027 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z5855,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3253 127),Z6744,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3299 127),Z6777,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4256 u86 86),Z7454,(R u15 Z764 15)⟩,⟨(R u92 Z1644 92),Z5070,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u49 Z2610 49),Z5958,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3557,Z6908,Z194⟩,⟨(R u92 Z1016 92),(R Z4600 u102 102),Z7776,(R u92 Z1016 92)⟩,⟨Z1978,Z5221,Z1978,Z1978⟩,⟨(R Z2801 u86 86),Z6134,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z441 65),Z3749,Z7049,(R u65 Z441 65)⟩,⟨(R u24 Z1199 24),(R Z4781 u72 72),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2169,(R Z5402 u86 86),Z2169,Z2169⟩,⟨(R Z2990 u26 26),Z6334,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4022 u72 72),Z7224,(R u79 Z645 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4903 u72 72),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u112 Z2378 112),Z5736,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3184,Z6658,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,Z6817,(R u1 Z37 1)⟩,⟨Z864,Z4322,Z7586,Z864⟩,⟨Z1808,Z5127,Z1808,Z1808⟩,⟨(R u36 Z2666 36),Z6003,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,Z6942,(R u65 Z237 65)⟩,⟨Z1075,Z4664,Z7801,Z1075⟩,⟨(R Z2024 u111 111),Z5297,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z2846 127),Z6170,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3828,Z7104,(R u90 Z491 90)⟩,⟨(R u90 Z1268 90),(R Z4801 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2224 108),Z5457,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3024 63),Z6439,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z690,Z4076,Z7263,Z690⟩,⟨Z1478,(R Z4941 u86 86),Z1478,Z1478⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z5797 u102 102),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3212,Z6702,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z6856,Z88⟩,⟨Z940,(R Z4434 u102 102),Z7627,Z940⟩,⟨Z1871,(R Z5162 u102 102),Z1871,Z1871⟩,⟨Z2700,Z6042,Z2700,Z2700⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3652,Z7001,(R (R Z294 u72 72) u86 86)⟩,⟨Z1093,(R Z4734 u72 72),Z7831,Z1093⟩,⟨Z2083,(R Z5345 u86 86),Z2083,Z2083⟩,⟨Z2896,Z6223,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z544 79),Z3866,Z7149,(R u79 Z544 79)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z4850 u72 72) u102 102),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2321,(R Z5624 u102 102),Z2321,Z2321⟩,⟨(R (R Z3096 u28 28) u44 44),Z6570,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z715,(R Z4128 u86 86),Z7296,Z715⟩,⟨Z1508,Z5004,Z1508,Z1508⟩,⟨(R u113 Z2531 113),Z5823,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3229,Z6728,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3495,Z6881,(R u36 Z148 36)⟩,⟨(R u24 Z976 24),Z4528,Z7715,(R u24 Z976 24)⟩,⟨Z1923,(R Z5197 u86 86),Z1923,Z1923⟩,⟨Z2753,Z6090,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z346 79),Z3703,Z7021,(R u79 Z346 79)⟩,⟨(R u24 Z1183 24),(R (R Z4759 u72 72) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2135,(R Z5370 u86 86),Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6271,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 Z600 108),(R Z3976 u72 72),Z7177,(R u108 Z600 108)⟩,⟨(R u92 Z1376 92),(R Z4877 u72 72),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2353,Z5700,Z2353,Z2353⟩,⟨(R u63 Z3127 63),Z6615,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4184,Z7381,(R u15 Z741 15)⟩,⟨(R u90 Z1539 90),Z5033,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2548 49),Z5866,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),Z6748,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z6785,(R u65 Z24 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4272 u86 86),Z7466,(R u112 (R u79 Z788 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5076 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z5963,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3572,Z6914,(R u1 Z206 1)⟩,⟨Z1037,(R Z4612 u102 102),Z7783,Z1037⟩,⟨Z1998,Z5255,Z1998,Z1998⟩,⟨(R (R Z2805 u86 86) u102 102),Z6142,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3769,Z7055,(R u65 Z450 65)⟩,⟨(R u24 Z1204 24),(R (R Z4786 u72 72) u86 86),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u108 Z2178 108),(R Z5410 u86 86),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z2998 90),Z6342,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4032 u72 72),Z7240,(R u79 Z656 79)⟩,⟨(R u92 Z1439 92),(R Z4912 u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u112 Z2386 112),Z5741,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3194,Z6666,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3397,Z6833,(R u1 Z41 1)⟩,⟨(R Z888 u26 26),(R Z4334 u102 102),Z7602,(R Z888 u26 26)⟩,⟨(R Z1814 u100 100),Z5135,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2680,Z6018,Z2680,Z2680⟩⟩,⟨⟨Z247,Z3618,Z6963,Z247⟩,⟨(R u24 Z1080 24),Z4684,Z7812,(R u24 Z1080 24)⟩,⟨(R Z2029 u111 111),(R Z5315 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2852 127),Z6183,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z502 90),Z3832,Z7126,(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4806 u72 72),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z5462,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u127 Z3045 127),Z6499,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z695,(R Z4088 u102 102),Z7274,Z695⟩,⟨Z1491,(R Z4946 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R Z5802 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3216,Z6710,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,Z6862,(R u1 Z104 1)⟩,⟨Z950,Z4470,Z7631,Z950⟩,⟨Z1881,Z5166,Z1881,Z1881⟩,⟨(R u49 Z2717 49),Z6058,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3665,Z7006,(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R Z4740 u72 72),Z7839,Z1129⟩,⟨(R Z2104 u33 33),(R Z5351 u86 86),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2906,Z6230,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z556 79),Z3875,Z7155,(R u79 Z556 79)⟩,⟨(R u90 Z1332 90),(R Z4854 u72 72),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2330,Z5656,Z2330,Z2330⟩,⟨(R u108 Z3105 108),Z6579,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z719,Z4140,Z7331,Z719⟩,⟨Z1515,Z5009,Z1515,Z1515⟩,⟨(R u113 Z2535 113),Z5831,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),Z6732,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3501,Z6886,(R u36 Z159 36)⟩,⟨(R u24 Z983 24),Z4536,Z7721,(R u24 Z983 24)⟩,⟨(R u34 Z1930 34),(R Z5202 u86 86),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2768,Z6095,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z369 24),Z3719,Z7032,(R u24 Z369 24)⟩,⟨(R u24 Z1187 24),(R Z4766 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2143,(R (R Z5387 u86 86) u102 102),Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z6283,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z606 108),(R Z3984 u72 72),Z7185,(R u108 Z606 108)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z4884 u72 72),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2357,(R Z5719 u102 102),Z2357,Z2357⟩,⟨(R u127 Z3152 127),Z6623,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4202,Z7394,(R u79 Z745 79)⟩,⟨Z1553,Z5044,Z1553,Z1553⟩,⟨(R u113 Z2568 113),Z5883,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3266 63),Z6755,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3324,Z6791,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4284 u86 86),Z7472,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5081 u86 86),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2635 113),Z5979,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3589,Z6924,(R u1 Z213 1)⟩,⟨Z1046,Z4624,Z7791,Z1046⟩,⟨Z2006,Z5261,Z2006,Z2006⟩,⟨(R u63 Z2814 63),Z6154,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z472,Z3794,Z7074,Z472⟩,⟨Z1247,(R (R Z4791 u72 72) u86 86),Z1247,Z1247⟩,⟨(R Z2210 u44 44),Z5432,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u90 Z3006 90),Z6414,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4046 u72 72),Z7245,(R u79 Z660 79)⟩,⟨Z1452,(R Z4921 u86 86),Z1452,Z1452⟩,⟨(R Z2399 u102 102),Z5751,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3198,Z6690,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3418,Z6838,(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z913 u86 86),Z4352,Z7610,(R Z913 u86 86)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z5141,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨Z2688,Z6026,Z2688,Z2688⟩⟩,⟨⟨Z259,Z3635,Z6983,Z259⟩,⟨Z1085,Z4700,Z7816,Z1085⟩,⟨(R u36 Z2036 36),(R Z5320 u86 86),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u24 Z2874 24),Z6202,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z512,Z3848,Z7139,Z512⟩,⟨(R u90 Z1319 90),(R Z4811 u72 72),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5501,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3061 127),Z6507,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z704,Z4104,Z7279,Z704⟩,⟨Z1495,Z4955,Z1495,Z1495⟩,⟨(R u49 Z2518 49),(R Z5808 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3221,Z6716,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,Z6868,(R u65 Z118 65)⟩,⟨Z965,Z4484,Z7701,Z965⟩,⟨(R Z1896 u33 33),Z5177,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2732 113),Z6070,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3680,Z7012,(R u15 Z309 15)⟩,⟨Z1167,(R Z4748 u72 72),Z7851,Z1167⟩,⟨(R Z2109 u33 33),(R Z5360 u86 86),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2910 u88 88),Z6250,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z567,Z3880,Z7160,Z567⟩,⟨Z1341,(R (R Z4868 u72 72) u102 102),Z1341,Z1341⟩,⟨Z2340,(R Z5674 u102 102),Z2340,Z2340⟩,⟨(R u108 Z3111 108),Z6591,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z723,Z4148,Z7350,Z723⟩,⟨(R Z1526 u26 26),(R Z5022 u102 102),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2540 113),Z5844,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),Z6739,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z175,Z3519,Z6894,Z175⟩,⟨Z999,Z4546,Z7729,Z999⟩,⟨Z1934,(R Z5207 u86 86),Z1934,Z1934⟩,⟨Z2775,Z6103,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z414 1),Z3733,Z7036,(R u1 Z414 1)⟩,⟨(R u24 Z1191 24),(R Z4771 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u34 Z2153 34),(R Z5391 u86 86),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u113 Z2956 113),Z6291,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),(R Z3990 u72 72),Z7193,(R u108 (R u92 Z610 92) 108)⟩,⟨(R u92 Z1427 92),(R Z4889 u72 72),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2367,(R Z5724 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3163 127),Z6631,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4212,Z7420,(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5054,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),Z5911,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3273 63),Z6761,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38070 ok38070)
