import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s37031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 97867675353126) (lf 57349)) (node (lf 10805813393) (lf 963864889196724268) (lf 10805813393) (lf 10805813393)) (node (lf 127556637982856) (lf 9297933718055750565916) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788191944845590572) (lf 1099000915765919782) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731907717) (lf 3244369) (lf 655420) (lf 9731907717)) (node (lf 1400875) (lf 927847087293972544) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 9150449844055423057960) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1062972121699680338) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 3187075) (lf 111056849027132) (lf 3422724115)) (node (lf 1466533) (lf 6862891436130552741904) (lf 1466533) (lf 1466533)) (node (lf 68725718605909) (lf 9150449847353957941294) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114409) (lf 1044909887320621064) (lf 16712114409) (lf 16712114409))) (node (node (lf 1319065) (lf 954870333587488792) (lf 1319065) (lf 1319065)) (node (lf 68723839311917) (lf 6346382606463792283672) (lf 68723839311917) (lf 68723839311917)) (node (lf 7986815079) (lf 9298239993616737894484) (lf 7986815079) (lf 7986815079)) (node (lf 2023663) (lf 8707610890496253411364) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597575) (lf 3457327) (lf 1044926379994873894) (lf 1597575)) (node (lf 24741763391493) (lf 864786796906020910) (lf 24741763391493) (lf 24741763391493)) (node (lf 1663173) (lf 9150449837458353291292) (lf 1663173) (lf 1663173)) (node (lf 9298240007368016167084) (lf 14966931530) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 3490139) (lf 127556637229126) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 954876376337989699) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 117112149942421) (lf 9298140890235679752232) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724918087124272316500) (lf 7453223270889304653832) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944596496389) (lf 95668450910254) (lf 909834882237677636) (lf 15944596496389)) (node (lf 12282388647) (lf 8043537100045640073232) (lf 12282388647) (lf 12282388647)) (node (lf 843877) (lf 8855392018564662329398) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 7231871355800711905300) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 819744752848519196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253865320508) (lf 9150341748868272947224) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 66527500754985) (lf 122604673794056) (lf 66527500754985) (lf 66527500754985)) (node (lf 8657969217) (lf 127554355527716) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1220741) (lf 3506491) (lf 11409162282) (lf 1220741)) (node (lf 56628540153895) (lf 1135014320159031342) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071978770998051014) (lf 9298275991627431346204) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 1099000916571226162) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479498884) (lf 3342691) (lf 129756465823826) (lf 774704907479498884)) (node (lf 25841409253391) (lf 1117009268907638868) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430036119) (lf 7822257251347178405932) (lf 14430036119) (lf 14430036119)) (node (lf 8121147507) (lf 765686708812726280) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 878297594512916496) (lf 945864778902536262) (lf 1237015)) (node (lf 2040001) (lf 8043564121643404345360) (lf 2040001) (lf 2040001)) (node (lf 1892547) (lf 9298276008120105762874) (lf 1892547) (lf 1892547)) (node (lf 68727329366077) (lf 9932865556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270351) (lf 1116999920441557020) (lf 270351) (lf 270351)) (node (lf 1459212463387459588) (lf 7822284261949826400280) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712081641) (lf 12819005460) (lf 16712081641) (lf 16712081641)) (node (lf 3178761) (lf 7305793448880598712356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 945849386410852394) (lf 13355835527)) (node (lf 22542605918217) (lf 864793393975787578) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 6863008542915004121128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107241) (lf 1004418178912763974) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706439) (lf 3457393) (lf 9002893911361545863218) (lf 13892706439)) (node (lf 1466419) (lf 5756068777307456864272) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 8855392013067104190508) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 8707664918298619166728) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 1134996725959720976) (lf 1099005860212703324) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 9150449830861283524624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 7896161339924160348238) (lf 7315693605) (lf 7315693605)) (node (lf 1056887) (lf 882786896194338836) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 981891932425502760) (lf 1826967) (lf 1826967)) (node (lf 13893165191) (lf 7600815248872875294748) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 122606553006116) (lf 15906726059) (lf 15906726059)) (node (lf 3375385) (lf 1044925280483409956) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548869) (lf 3309863) (lf 11140726822) (lf 548869)) (node (lf 12953329809) (lf 1080958479508570156) (lf 12953329809) (lf 12953329809)) (node (lf 58829174300683) (lf 9150368772665060474908) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980484331) (lf 1004410480452206634) (lf 16980484331) (lf 16980484331))) (node (node (lf 11342651529) (lf 3293523) (lf 15838576700) (lf 11342651529)) (node (lf 32438613270539) (lf 954868679756505152) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327135158293) (lf 8855364989270316662824) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 6051198663690790535176) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 3391869) (lf 6174670908) (lf 10403094675)) (node (lf 1351829) (lf 7895909104260166680592) (lf 1351829) (lf 1351829)) (node (lf 6241820701) (lf 8043735274921919152174) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 1098953083654471688) (lf 2105593) (lf 2105593))) (node (node (lf 6107144219) (lf 1080953530968047640) (lf 6107144219) (lf 6107144219)) (node (lf 11658900736126696767516) (lf 7822122132363240767512) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040927463) (lf 9298239996915272777818) (lf 16040927463) (lf 16040927463)) (node (lf 1958079) (lf 7231889378995314442276) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3277107) (lf 7748515307749944885286) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 954858784151683107) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 8855364982673246896156) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 14966997074) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279627) (lf 3318163) (lf 115462277578826) (lf 10537279627)) (node (lf 1417261) (lf 981897981551394894) (lf 1417261) (lf 1417261)) (node (lf 1098995421161226388) (lf 7084333445201925619756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114419) (lf 9002749773083725561864) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981044251920580612) (lf 138551552344099) (lf 945863679390908484) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 6420241635954756255760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 9298239977124063477814) (lf 876647) (lf 876647)) (node (lf 16846315707) (lf 7231889370199221420052) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 864780749122306076) (lf 51131384569877) (lf 51131384569877)) (node (lf 140750441922720) (lf 7822194189957278826520) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282160193960349040680) (lf 1004411577682149384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17249050817) (lf 7231925407792333471780) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 129753781469226) (lf 13221798021)) (node (lf 100617059377319) (lf 878307492667850806) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 7084324435803647606824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 129757338239036) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 3309929) (lf 16375513180) (lf 3154255887)) (node (lf 11142328850567594852390) (lf 1117010368419266646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2040023) (lf 7600923344060025405484) (lf 2040023) (lf 2040023)) (node (lf 7986896983) (lf 107761266884616) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838675991) (lf 878304191582781456) (lf 1098987168514932806) (lf 5838675991)) (node (lf 16711688361) (lf 6863008529720864587792) (lf 16711688361) (lf 16711688361)) (node (lf 1925283) (lf 9298086860234290741312) (lf 1925283) (lf 1925283)) (node (lf 114852675792889672658419772) (lf 7231925398996240449556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 516111) (lf 783718705078321192) (lf 516111) (lf 516111)) (node (lf 1745093) (lf 8855364980474223640600) (lf 1745093) (lf 1745093)) (node (lf 9150666052579048063144) (lf 1004418175557320724) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391755) (lf 882795693092667428) (lf 3391755) (lf 3391755)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 11945869362) (lf 7305658333200028598407)) (node (lf 1333088032240467976) (lf 954865386523361338) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 133604958691475) (lf 9150404808059149271080) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507124990184) (lf 122609103241290) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44531361898505) (lf 3178869) (lf 1062947375842820146) (lf 44531361898505)) (node (lf 11289920813158002606098) (lf 6715299469142098378768) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696388745191374874) (lf 9298122878036193493036) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1693423836756623476) (lf 945830694041911304) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1261025489527685140) (lf 878294296514854936) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 855786745484361882) (lf 9298086833846011674640) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906709733) (lf 9298113889528636407886) (lf 15906709733) (lf 15906709733)) (node (lf 1007727) (lf 81370035126292) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 1116999921246863400) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 9150341751067296202780) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 12819152934) (lf 15772246187) (lf 15772246187)) (node (lf 3391773) (lf 1044925280483508260) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 129753513033766) (lf 1106053)) (node (lf 319523) (lf 1116999921515298860) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 8855274910680699322396) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 516156) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885902347) (lf 3359063) (lf 13153992772) (lf 2885902347)) (node (lf 102816082665643) (lf 981890282822516800) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135043605) (lf 8043735271623384268840) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 7748299118475156291592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 3539325) (lf 1098993765584617532) (lf 14161207443)) (node (lf 1499191) (lf 9297861653864642740240) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 8855401021365870575662) (lf 1827035) (lf 1827035)) (node (lf 8389615707) (lf 7231862348601457147924) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 1134996726496591896) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 6420223625954293252120) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 122608834625599) (lf 16040911047) (lf 16040911047)) (node (lf 8658067577) (lf 97867541135396) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 1044926379995037734) (lf 2483101701)) (node (lf 11342749829) (lf 963877534318641198) (lf 11342749829) (lf 11342749829)) (node (lf 61028331806735) (lf 9150539909450900865052) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449731119) (lf 15571083368) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279621) (lf 3473761) (lf 134153975529546) (lf 10537279621)) (node (lf 59927477723173) (lf 1135020366734786638) (lf 59927477723173) (lf 59927477723173)) (node (lf 1540295949585891398) (lf 7084369473998944649260) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16980582645) (lf 747672308961034248) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 878287698908119056) (lf 8560235113882099269700) (lf 10537312403)) (node (lf 2039991) (lf 7822194185559232315408) (lf 2039991) (lf 2039991)) (node (lf 106994141370981130044981282) (lf 9150449853951027707962) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9298289549712696230074) (lf 9002776801278559600660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164998020239958042) (lf 954852741669879836) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 614467) (lf 7822203197156533583896) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 122604673957896) (lf 136905372803303) (lf 136905372803303)) (node (lf 1157563659344281792) (lf 891802890870947876) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 7748434245155675324458) (lf 4764803079)) (node (lf 127005875364007) (lf 963877534855512118) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965201) (lf 8855211866882985787432) (lf 7583965201) (lf 7583965201)) (node (lf 70926084186217) (lf 1004413780731969604) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301985295) (lf 3244397) (lf 882803388063383602) (lf 5301985295)) (node (lf 131403384971431) (lf 1135026963804553306) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711852185) (lf 8855301941074556616748) (lf 16711852185) (lf 16711852185)) (node (lf 16712130791) (lf 115457848393736) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 927848735286345744) (lf 9002956974950468698186) (lf 10268893319)) (node (lf 33539064487979) (lf 7084387473004291375120) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 9150539929242110165056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139105067245805) (lf 9002812830075578630164) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319055) (lf 837761900606865448) (lf 1319055) (lf 1319055)) (node (lf 14295801989) (lf 9150539907251877609496) (lf 14295801989) (lf 14295801989)) (node (lf 7315742763) (lf 11006369828) (lf 7315742763) (lf 7315742763)) (node (lf 3490065) (lf 7748524313849688014884) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 115460666966066) (lf 13745036271621)) (node (lf 128104447402149) (lf 981886984287633466) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605361344659) (lf 7822257249148155150376) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 122609640030288) (lf 1990771) (lf 1990771))) (node (node (lf 1225023081257508878) (lf 3342709) (lf 945863679390810172) (lf 1225023081257508878)) (node (lf 16308953267) (lf 7822104113566684741648) (lf 16308953267) (lf 16308953267)) (node (lf 1126021967331868874) (lf 9150666019036560490540) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712130805) (lf 1098953083654209544) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893333) (lf 878297595049787416) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 9298113855443775946768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 9298239990318203011150) (lf 15906676933) (lf 15906676933)) (node (lf 2105591) (lf 1044916484390486036) (lf 2105591) (lf 2105591))) (node (node (lf 270365) (lf 878297596391964716) (lf 270365) (lf 270365)) (node (lf 13356277897) (lf 6862963500321660567580) (lf 13356277897) (lf 13356277897)) (node (lf 62129722712109) (lf 1004410480183771174) (lf 62129722712109) (lf 62129722712109)) (node (lf 3440927) (lf 9003056033251550101540) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 882796790993616934) (lf 1597573)) (node (lf 1368227) (lf 1135014320024813612) (lf 1368227) (lf 1368227)) (node (lf 14698504331) (lf 7822284264148849655836) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 14966882372) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171595) (lf 3490135) (lf 129755526299716) (lf 1171595)) (node (lf 129205167038635) (lf 1116998271643877440) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916741) (lf 8855401018067335692328) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867109) (lf 90169080578056) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 891820483728162884) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 6862945479326081286160) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 193520221159456) (lf 7600923349557583544374) (lf 193520221159456) (lf 193520221159456)) (node (lf 8255266875) (lf 8707601874500905631764) (lf 8255266875) (lf 8255266875))) (node (node (lf 14698111123) (lf 774708756574732316) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 7600815246673852039192) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 1004393985495842824) (lf 15503777959) (lf 15503777959)) (node (lf 8658034801) (lf 111061680865316) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 97867943788586) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 1080971124630487086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920481182758551566) (lf 9150566931048665137180) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319))) (node (node (lf 1417361) (lf 3162467) (lf 15838576720) (lf 1417361)) (node (lf 15906218155) (lf 963886881576763476) (lf 15906218155) (lf 15906218155)) (node (lf 14430134471) (lf 8855256905078282829868) (lf 14430134471) (lf 14430134471)) (node (lf 16980549845) (lf 93467615510536) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537312389) (lf 878294295977984016) (lf 1098986069003305028) (lf 10537312389)) (node (lf 16711606441) (lf 6715398548333900709904) (lf 16711606441) (lf 16711606441)) (node (lf 1876163) (lf 8855392020763685584954) (lf 1876163) (lf 1876163)) (node (lf 68727732019261) (lf 108861583835156) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10805813397) (lf 981891931620196380) (lf 10805813397) (lf 10805813397)) (node (lf 1663171) (lf 7084387477402337886232) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 1062972116733624328) (lf 136905372803301) (lf 136905372803301)) (node (lf 3285391) (lf 90166127984676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 93464662868010) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1080971125167358006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026200147) (lf 7084333443002902364200) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577312605488510992464) (lf 1062972120760156228) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892722831) (lf 3211631) (lf 1062947375842558002) (lf 13892722831)) (node (lf 1071961176664260774) (lf 1135039058432458864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 8855364991469339918380) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781975) (lf 134149546344456) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 1080953530431176720) (lf 134148203970640) (lf 14429642887)) (node (lf 67624059232299) (lf 7822284257551779889168) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047258181) (lf 9298140903429819285568) (lf 7047258181) (lf 7047258181)) (node (lf 140754468946164) (lf 945837291111677972) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1269903) (lf 954855490918711336) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 6420223628153316507676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 122606552842276) (lf 7181262891) (lf 7181262891)) (node (lf 3227925) (lf 909817290856939556) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740061028098481635332) (lf 3359055) (lf 134152364916786) (lf 9740061028098481635332)) (node (lf 11342749833) (lf 1116994973108994106) (lf 11342749833) (lf 11342749833)) (node (lf 8929206032956583854226) (lf 7600923341861002149928) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 129757338239056) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715081) (lf 3449251) (lf 1098986069003108412) (lf 10805715081)) (node (lf 102816619585683) (lf 9297843639466133225488) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 7822239238048180518958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2040055) (lf 8560172030501967134728) (lf 2040055) (lf 2040055))) (node (node (lf 10268876937) (lf 864780748853870616) (lf 10268876937) (lf 10268876937)) (node (lf 33539064438813) (lf 9150666003643397701648) (lf 33539064438813) (lf 33539064438813)) (node (lf 15369543845) (lf 8855419056655101018196) (lf 15369543845) (lf 15369543845)) (node (lf 2056439) (lf 747687702123823140) (lf 2056439) (lf 2056439))) (node (node (lf 4362346513) (lf 864785697394393132) (lf 4362346513) (lf 4362346513)) (node (lf 1908933) (lf 7895981168451274506268) (lf 1908933) (lf 1908933)) (node (lf 13429788193594314408036) (lf 1004418176765280294) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178789) (lf 765703200144965670) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 11140562982) (lf 90117)) (node (lf 12953329821) (lf 963877534184423468) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 7084333436405832597532) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358828) (lf 12819185706) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11342520453) (lf 3162451) (lf 14093533244) (lf 11342520453)) (node (lf 32438747504683) (lf 927848738507571264) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 9298023796645367906344) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 1099000918718709842) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 3219847) (lf 1044946171204288572) (lf 5570207763)) (node (lf 1466517) (lf 7084252365015470014480) (lf 1466517) (lf 1466517)) (node (lf 51133398294557) (lf 9298023799943902789678) (lf 51133398294557) (lf 51133398294557)) (node (lf 2040053) (lf 945830694713180168) (lf 2040053) (lf 2040053))) (node (node (lf 1253513) (lf 963859940656201752) (lf 1253513) (lf 1253513)) (node (lf 68723839311901) (lf 6420169582758764707864) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 9298276022413756923988) (lf 7047274567) (lf 7047274567)) (node (lf 2023647) (lf 9002758795676143108132) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1204363) (lf 3506479) (lf 1062940778772791334) (lf 1204363)) (node (lf 55528357437477) (lf 878307492130979886) (lf 55528357437477) (lf 55528357437477)) (node (lf 1941707) (lf 9298023790048298139676) (lf 1941707) (lf 1941707)) (node (lf 1957999) (lf 655423) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3539291) (lf 129755660517446) (lf 11476885643)) (node (lf 8633859947400709554314) (lf 954876383787122766) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16443416773) (lf 9150666016837537234984) (lf 16443416773) (lf 16443416773)) (node (lf 13724936101522781798484) (lf 738665111048454152) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 107214866432035) (lf 7748542345840383574084) (lf 46731190542357)) (node (lf 12282290327) (lf 8855193839290336739344) (lf 12282290327) (lf 12282290327)) (node (lf 876645) (lf 9298113876334496874550) (lf 876645) (lf 876645)) (node (lf 16980599003) (lf 7748380189865518874644) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 878301993364799516) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 9297915701458217795608) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 882810539452432392) (lf 66528037642341) (lf 66528037642341)) (node (lf 1056833) (lf 129753378816036) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1351813) (lf 3178813) (lf 115460130095146) (lf 1351813)) (node (lf 56628540203047) (lf 837769597188259894) (lf 56628540203047) (lf 56628540203047)) (node (lf 999912930287337614) (lf 6420241649148895789096) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 122608700391484) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3178857) (lf 134154512400466) (lf 1171471)) (node (lf 61026049810471) (lf 1135023667417153620) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 8855274919476792344620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 8560054936911655288840) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910035) (lf 819744752043212816) (lf 1098987168514834502) (lf 1677910035)) (node (lf 1384601) (lf 8855220860888101011472) (lf 1384601) (lf 1384601)) (node (lf 1892515) (lf 7822347334334842257472) (lf 1892515) (lf 1892515)) (node (lf 68727329235005) (lf 127553281785876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 1134996726765027356) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 8855301930079440338968) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803241) (lf 14966489108) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211529) (lf 7453367401470543560740) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 9002956957358282653738) (lf 11208417415)) (node (lf 57727112241189) (lf 878307492936286266) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 7822239234749645635624) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 1099000917913403462) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892968591) (lf 3482023) (lf 945853783786258482) (lf 13892968591)) (node (lf 32439284424723) (lf 6198790635077291409424) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626072694811) (lf 9150539918246993887276) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528440393833) (lf 882780298319200264) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18143619751945) (lf 1135014318145765392) (lf 9003074085033454960744) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 9298023783451228373008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 8043735292514105196622) (lf 7852564549) (lf 7852564549)) (node (lf 1056879) (lf 882786896999645204) (lf 1056879) (lf 1056879))) (node (node (lf 1564815) (lf 1080956280485314600) (lf 1564815) (lf 1564815)) (node (lf 15503909063) (lf 7822176177757792567324) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 1004418176631062564) (lf 16040943819) (lf 16040943819)) (node (lf 3408153) (lf 1098968476817162276) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155655) (lf 3424553) (lf 115459861659686) (lf 155655)) (node (lf 864779649611399312) (lf 1080958476085649452) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12175328519692063694914) (lf 7084387479601361141788) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127639725) (lf 891817740988891178) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6198790635083801870468) (lf 3342675) (lf 16375513148) (lf 6198790635083801870468)) (node (lf 58827831877675) (lf 954870336271843392) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327672045637) (lf 9150512894450206359592) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 81372987424776) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 3416479) (lf 129749620490300) (lf 12013707411)) (node (lf 2007205) (lf 8043483056850111528976) (lf 2007205) (lf 2007205)) (node (lf 8389369885) (lf 8855392014166615818286) (lf 8389369885) (lf 8389369885)) (node (lf 2040041) (lf 8707908112678497615880) (lf 2040041) (lf 2040041))) (node (node (lf 6107127827) (lf 1080971123154092056) (lf 6107127827) (lf 6107127827)) (node (lf 11658900734477227884572) (lf 8855139800492854706200) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16577798375) (lf 9298276025712291807322) (lf 16577798375) (lf 16577798375)) (node (lf 1827007) (lf 7305676355290286866468) (lf 1827007) (lf 1827007)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 882796792604295206) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 954858789453594670) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523139655) (lf 9150512887853136592924) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 1564764) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187979) (lf 3375457) (lf 13556744266) (lf 1187979)) (node (lf 33538124898341) (lf 1080977171206242382) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 7822203208151649861676) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 6272640657369000624136) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046450943836164) (lf 734170311808974864) (lf 107758314192964) (lf 10182981046450943836164)) (node (lf 1581239) (lf 6715389541134645952528) (lf 1581239) (lf 1581239)) (node (lf 942183) (lf 7600923351756606799930) (lf 942183) (lf 942183)) (node (lf 16846250203) (lf 765693305882492948) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478020867438799962132) (lf 878307490923020316) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1597507) (lf 8855211858086892765208) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 909832137216704520) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17249018097) (lf 7453286336677250744356) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1105927) (lf 3375425) (lf 134151828045866) (lf 1105927)) (node (lf 96218610196615) (lf 927841589735833654) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965263) (lf 7600833269868454576168) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 891820491177246788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 3342697) (lf 129757942218856) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 1135024766928781398) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761433) (lf 7822284272944942678060) (lf 1761433) (lf 1761433)) (node (lf 7986896951) (lf 108860778528776) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838659603) (lf 864780748316999696) (lf 945866977925791818) (lf 5838659603)) (node (lf 16711688345) (lf 7084369458605781860368) (lf 16711688345) (lf 16711688345)) (node (lf 1990851) (lf 7896161332227578953792) (lf 1990851) (lf 1990851)) (node (lf 114852675792889672658288700) (lf 7453286327881157722132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551816850932691550222) (lf 878297596123529256) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1876165) (lf 7896161310237346398232) (lf 1876165) (lf 1876165)) (node (lf 1925227) (lf 1062954525352886292) (lf 1925227) (lf 1925227)) (node (lf 3457291) (lf 8560172045895129923620) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1122313) (lf 3260743) (lf 107764085456946) (lf 1122313)) (node (lf 1333122667058085924) (lf 954870335869190202) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 133605361377491) (lf 9297978760649094119464) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541484) (lf 1062972121162809418) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44532435656713) (lf 3228021) (lf 1098976173398655026) (lf 44532435656713)) (node (lf 11289920815357025861650) (lf 6862873421732043227152) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765696388745191309338) (lf 8855419034664868462636) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1693419988264583272) (lf 74772965195784) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261021641035644936) (lf 774708756306296856) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1126004372998078634) (lf 8043735258429244735504) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443580645) (lf 8855419053356566134862) (lf 16443580645) (lf 16443580645)) (node (lf 974959) (lf 1098959680724140052) (lf 974959) (lf 974959))) (node (node (lf 2214830105) (lf 1134999476013858856) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 9297915703657241051164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 14966636582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490077) (lf 1062939679261425700) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 134151559610406) (lf 1138821)) (node (lf 352291) (lf 1135001672419213347) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 9150422815860589019164) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 1564732) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033385995) (lf 3408215) (lf 115461874925636) (lf 5033385995)) (node (lf 96218878664843) (lf 981891934036115520) (lf 96218878664843) (lf 96218878664843)) (node (lf 12544308438262509879364) (lf 8855392010868080934952) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 9002677715489687502856) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 3359103) (lf 127550328897596) (lf 12013756563)) (node (lf 30239992635415) (lf 6346436645261274316816) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 9150666020136072118318) (lf 1827031) (lf 1827031)) (node (lf 8389615675) (lf 738671708118220820) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 1135014318682636312) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 6715371531134182948888) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1004384089891045384) (lf 16040911015) (lf 16040911015)) (node (lf 8658067569) (lf 11006345252) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3473719) (lf 9002956955159259398182) (lf 4630585349)) (node (lf 15369314469) (lf 981880387217866798) (lf 15369314469) (lf 15369314469)) (node (lf 61028197556295) (lf 9298113862040845713436) (lf 61028197556295) (lf 61028197556295)) (node (lf 110620845065368920025317422) (lf 15839256684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187973) (lf 3490145) (lf 14093533264) (lf 1187973)) (node (lf 1351139265865949226) (lf 1135020368882270286) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1540278906820018198) (lf 7600878308063751618604) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16712114405) (lf 747672310303211528) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408787) (lf 756683904920084496) (lf 9002956971651933814852) (lf 14295408787)) (node (lf 12953510057) (lf 8855211853688846254096) (lf 12953510057) (lf 12953510057)) (node (lf 1892581) (lf 9298023806540972556346) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 97866467393556) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020038606868) (lf 954870333855924252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 8855220865286147522584) (lf 680003) (lf 680003)) (node (lf 16175145191) (lf 1004418174752014344) (lf 16175145191) (lf 16175145191)) (node (lf 3162371) (lf 909817289648865316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 9002812842170206535722) (lf 4764852231)) (node (lf 127005875298439) (lf 981884785264377910) (lf 127005875298439) (lf 127005875298439)) (node (lf 1513271052884099088) (lf 9150359772062875484200) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129722695761) (lf 107764957970500) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956875) (lf 3260781) (lf 97861904072754) (lf 9731956875)) (node (lf 131403384971407) (lf 1135026965952036954) (lf 131403384971407) (lf 131403384971407)) (node (lf 2039961) (lf 9150449846254446313516) (lf 2039961) (lf 2039961)) (node (lf 16712130743) (lf 9127559176) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 954870333050617872) (lf 1098989367538188362) (lf 12282159251)) (node (lf 33539064487963) (lf 9150422809263519252496) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876069) (lf 9298113881832055013440) (lf 1876069) (lf 1876069)) (node (lf 141304224719085) (lf 882786895388966932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564833) (lf 878304193193394216) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 9298113859841822457880) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 12819136548) (lf 7449960523) (lf 7449960523)) (node (lf 3522833) (lf 891802892347424804) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3195211) (lf 11946131506) (lf 22541666230281)) (node (lf 11342766217) (lf 981891933633462330) (lf 11342766217) (lf 11342766217)) (node (lf 8929206034056162730178) (lf 8043618178033072422952) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986913395) (lf 12818546768) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389081661512728584) (lf 3252619) (lf 107758314094652) (lf 10035389081661512728584)) (node (lf 12550824083) (lf 8043465042451602014224) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 9298239971626505338924) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16712130805) (lf 882780299124572168) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893321) (lf 878301993096364056) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 9298122862643030704144) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676901) (lf 8043744303011894837332) (lf 15906676901) (lf 15906676901)) (node (lf 2105583) (lf 9003056024455457079316) (lf 2105583) (lf 2105583))) (node (node (lf 2214797329) (lf 819749701120606252) (lf 2214797329) (lf 2214797329)) (node (lf 1908935) (lf 7084324429206577840156) (lf 1908935) (lf 1908935)) (node (lf 68727060930661) (lf 1004411579695415334) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473695) (lf 9003074047650059616292) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 91264834306086) (lf 1138823)) (node (lf 1400995) (lf 819750800632234030) (lf 1400995) (lf 1400995)) (node (lf 15772246155) (lf 7896071240443822080028) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 13289119814) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269899) (lf 3539287) (lf 134153572876356) (lf 1269899)) (node (lf 102816082649227) (lf 1116999922857476160) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416787) (lf 9150548923247225389096) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867093) (lf 738665109706276872) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 3506559) (lf 891820484533469252) (lf 1220629)) (node (lf 11437512784544503578662) (lf 7084306408210998558736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193522637176864) (lf 7822284278442500816950) (lf 193522637176864) (lf 193522637176864)) (node (lf 8255135803) (lf 9002749779680795328532) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 878296495806578716) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 7822176175558769311768) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 860280996443275272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1056889) (lf 11006509092) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1122437) (lf 3391803) (lf 11408998442) (lf 1122437)) (node (lf 1368103) (lf 1116988376039227438) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758518798) (lf 9298140883638609985564) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194287) (lf 1004411580500721714) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286277) (lf 3195235) (lf 16375513168) (lf 1286277)) (node (lf 15906218149) (lf 981901277938794580) (lf 15906218149) (lf 15906218149)) (node (lf 16577650899) (lf 9297978762848117375020) (lf 16577650899) (lf 16577650899)) (node (lf 16443547861) (lf 6567806576947399835656) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295474325) (lf 774708755769425936) (lf 8707908145663846449220) (lf 14295474325)) (node (lf 16711606425) (lf 7084333429808762830864) (lf 16711606425) (lf 16711606425)) (node (lf 1876131) (lf 9298113878533520130106) (lf 1876131) (lf 1876131)) (node (lf 70926889558125) (lf 111060607123476) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 87971467575444) (lf 1080953531236483100) (lf 87971467575444) (lf 87971467575444)) (node (lf 1728707) (lf 7822257240352062128152) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 1099000913752653832) (lf 16175145189) (lf 16175145189)) (node (lf 3293443) (lf 1044925280483246116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 882798990822244394) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 1116999922186387510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 63228026216531) (lf 7822203205952626606120) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242064) (lf 1099000917779185732) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222795) (lf 3285391) (lf 882803388868755506) (lf 11745222795)) (node (lf 1071961176664260750) (lf 1135039060579942512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626206978131) (lf 9298086849239174463532) (lf 67626206978131) (lf 67626206978131)) (node (lf 16577781943) (lf 801715504489578504) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1080971122617221136) (lf 1044950569250947154) (lf 14429905047)) (node (lf 67624059232283) (lf 7896071233846752313360) (lf 67624059232283) (lf 67624059232283)) (node (lf 7047258149) (lf 9150666030031676768320) (lf 7047258149) (lf 7047258149)) (node (lf 140754468946156) (lf 81370034962452) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1564827) (lf 954870334661230632) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 6715371533333206204444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 1004410480049553444) (lf 16040960235) (lf 16040960235)) (node (lf 3277077) (lf 9002920925262728740900) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061028098951421956) (lf 3457359) (lf 13153894460) (lf 9740061028098951421956)) (node (lf 15637749925) (lf 1116999922454822970) (lf 15637749925) (lf 15637749925)) (node (lf 8929206034056095482002) (lf 7822284270745919422504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 134153237332048) (lf 8255332435) (lf 8255332435))) (node (node (lf 87970662170760) (lf 3473785) (lf 108857825738812) (lf 87970662170760)) (node (lf 133603213631667) (lf 6198808649475800924176) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241869909) (lf 7822257252446690033710) (lf 6241869909) (lf 6241869909)) (node (lf 17249018101) (lf 8707745983091911983112) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268876937) (lf 878307490654584856) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860077) (lf 9298239956233342550032) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041038983332) (lf 9150566961834990714964) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2056431) (lf 7231871364596804927524) (lf 2056431) (lf 2056431))) (node (node (lf 270353) (lf 878307491996762156) (lf 270353) (lf 270353)) (node (lf 1613961) (lf 8043555121041219354652) (lf 1613961) (lf 1613961)) (node (lf 110016824881924623630630956) (lf 122606687322150) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195173) (lf 7231889380094826070054) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 107763280150566) (lf 155653)) (node (lf 10805780625) (lf 981879287706239020) (lf 10805780625) (lf 10805780625)) (node (lf 58829979639883) (lf 7822203199355556839452) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 14966669354) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268844169) (lf 3227987) (lf 753724) (lf 10268844169)) (node (lf 25841543503883) (lf 954868679756480547) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327135158341) (lf 7822347321140702724136) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 129757338239068) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 3277179) (lf 1062960569982206012) (lf 5570453523)) (node (lf 2007219) (lf 7600761199080276983824) (lf 2007219) (lf 2007219)) (node (lf 68725718605853) (lf 7822347324439237607470) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018089) (lf 9002956938666584981512) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269787) (lf 963877532842246168) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 6862891440528599253016) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 9298140915524447191126) (lf 7047274535) (lf 7047274535)) (node (lf 2023615) (lf 93469494558756) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3162419) (lf 1098969576328626214) (lf 1335435)) (node (lf 10773096719422698307588) (lf 927837191689322542) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1941701) (lf 7822347314543632957468) (lf 1941701) (lf 1941701)) (node (lf 7584211051) (lf 1564752) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624369291) (lf 3244381) (lf 134153707094086) (lf 13624369291)) (node (lf 8633913990596238000266) (lf 963883583041880142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295802005) (lf 9298239969427482083368) (lf 14295802005) (lf 14295802005)) (node (lf 13724936103172250566740) (lf 738665111853760520) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182728842672787832836) (lf 116561319460899) (lf 909834883042984004) (lf 10182728842672787832836)) (node (lf 16577388711) (lf 9150341744470226436112) (lf 16577388711) (lf 16577388711)) (node (lf 942181) (lf 8855401025763917086774) (lf 942181) (lf 942181)) (node (lf 16980598971) (lf 9002758786880050085908) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 837759151358033948) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705601568) (lf 6862963498122637312024) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500738601) (lf 1004410478170505224) (lf 66527500738601) (lf 66527500738601)) (node (lf 17249050873) (lf 134151425392676) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1613957) (lf 3244349) (lf 11409260586) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 878304194132918326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998050958) (lf 6715389554328785485864) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 122608834625596) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 3211625) (lf 15570108508) (lf 1140973579)) (node (lf 61026049810447) (lf 981902379597906006) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761493) (lf 9150422824656682041388) (lf 1761493) (lf 1761493)) (node (lf 8121147479) (lf 97865662087176) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 878301992559493136) (lf 945864779573641286) (lf 1677910023)) (node (lf 2039977) (lf 9150368766067990708240) (lf 2039977) (lf 2039977)) (node (lf 1990891) (lf 7896134310629814681664) (lf 1990891) (lf 1990891)) (node (lf 68726792364093) (lf 129752305074196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 1135014318951071772) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 9298023787849274884120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145129) (lf 81368088805396) (lf 16175145129) (lf 16175145129)) (node (lf 3293449) (lf 882795692287361060) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 1062942977796309034) (lf 13355901063)) (node (lf 57727112241161) (lf 927843788759089210) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361361107) (lf 7896026211044618059816) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731837160) (lf 111063492853834) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 8707809056576439468082) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 6346364587667236257808) (lf 63225878470707) (lf 63225878470707)) (node (lf 12765696388745191374922) (lf 9298113870836938735660) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 70926621122665) (lf 909801896486076424) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330320810210796666888) (lf 734172511369134104) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 7822347307946563190800) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 8855392031758801862734) (lf 7852564517) (lf 7852564517)) (node (lf 1056831) (lf 8560172037099036901396) (lf 1056831) (lf 1056831))) (node (node (lf 1826959) (lf 1080971124227833896) (lf 1826959) (lf 1826959)) (node (lf 14430036103) (lf 8043537106642709839900) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 122606553104420) (lf 16040943787) (lf 16040943787)) (node (lf 3424537) (lf 945846087875969060) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3457321) (lf 11140825126) (lf 155659)) (node (lf 1335331) (lf 1080971124496269356) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 7600896313666168111132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 12819251250) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 3391829) (lf 108864805060676) (lf 2885804043)) (node (lf 32438747488267) (lf 963875884313002048) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995510293) (lf 9298086847040151207976) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 666607515668217864) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 3473789) (lf 134148203872316) (lf 14161191059)) (node (lf 2007189) (lf 8855139796094808195088) (lf 2007189) (lf 2007189)) (node (lf 68725718556701) (lf 9150539919346505515054) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 6125057704176870785044) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 1116982327987077144) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 9297861658262689251352) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 9298276037806919712880) (lf 15638257863) (lf 15638257863)) (node (lf 9445859000902036996286) (lf 765702101975515172) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3326259) (lf 8707745999584586399782) (lf 1089541)) (node (lf 10773348923200854310916) (lf 954858784151855150) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 61028331806791) (lf 8043735265026314502172) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449960527) (lf 1826908) (lf 7449960527) (lf 7449960527))) (node (node (lf 1286283) (lf 3408225) (lf 127556905664586) (lf 1286283)) (node (lf 59926403964965) (lf 1080977173353726030) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426781003847) (lf 8855220876281263800364) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662549) (lf 91268592222216) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981046451145187332) (lf 878285499884830736) (lf 1098986069003206724) (lf 10182981046451145187332)) (node (lf 1499305) (lf 7084324422609508073488) (lf 1499305) (lf 1499305)) (node (lf 942187) (lf 7822284280641524072506) (lf 942187) (lf 942187)) (node (lf 16846250171) (lf 765693306687799316) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164982626875818004) (lf 927831143905607708) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 565315) (lf 9297933715856727310360) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 1004413776705437704) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 17249018049) (lf 801730898994544676) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 801734196187250730) (lf 1006706695)) (node (lf 127005338443943) (lf 927848737836482614) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465169) (lf 7822194198753371848744) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946257) (lf 1004411581708681284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301723147) (lf 3178861) (lf 134155988795496) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 1080983770423492698) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2040021) (lf 7896071249239915102252) (lf 2040021) (lf 2040021)) (node (lf 7986667575) (lf 111059801817096) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 878307490117713936) (lf 1098989367538090058) (lf 5838921751)) (node (lf 1116998272919339160) (lf 7822239221555506102288) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1990819) (lf 8043735284817523802176) (lf 1990819) (lf 1990819)) (node (lf 114852675792889672121417788) (lf 801722102901522452) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 819747502097350696) (lf 1319067) (lf 1319067)) (node (lf 1613957) (lf 8043735262827291246616) (lf 1613957) (lf 1613957)) (node (lf 7449976939) (lf 1099000914557960212) (lf 7449976939) (lf 7449976939)) (node (lf 3375377) (lf 8707745998485074772004) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 111062620389426) (lf 13745036271623)) (node (lf 11342766245) (lf 963872585778118714) (lf 11342766245) (lf 11342766245)) (node (lf 120410953375891) (lf 7084387486198430908456) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541480) (lf 1099000918181838922) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1224996691971784712) (lf 3277173) (lf 8707908135768241799218) (lf 1224996691971784712)) (node (lf 12550856883) (lf 7084234350616960499728) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855819) (lf 9150566939844758159404) (lf 138003407855819) (lf 138003407855819)) (node (lf 1693423836756623464) (lf 1044909887320457224) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1261025489527685128) (lf 878296495538143256) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1126004372998078618) (lf 8855391997673941401616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241445) (lf 9298140911126400680014) (lf 15638241445) (lf 15638241445)) (node (lf 14093889000144529899582) (lf 945837291782946836) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 2214830097) (lf 1135014319756378152) (lf 2214830097) (lf 2214830097)) (node (lf 1630405) (lf 6420241642551826022428) (lf 1630405) (lf 1630405)) (node (lf 1941613) (lf 1004400584578973734) (lf 1941613) (lf 1941613)) (node (lf 3522845) (lf 1098968476817260580) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 801731997163995174) (lf 1204357)) (node (lf 417827) (lf 1135001675037114412) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 9297996768450533867548) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 1826876) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5033517067) (lf 3424599) (lf 13154091076) (lf 5033517067)) (node (lf 129204361732267) (lf 1080969474624847936) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544308438262509879316) (lf 9150539916047970631720) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867123) (lf 6125057697579801018376) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 3383707) (lf 134148203970620) (lf 14161240211)) (node (lf 65424633258023) (lf 6420223621556246741008) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827023) (lf 9298239972726016966702) (lf 1827023) (lf 1827023)) (node (lf 8255332443) (lf 7748371182666264117268) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698127515) (lf 756694358065217564) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 6862945483724127797272) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 860277697908342792) (lf 16577781959) (lf 16577781959)) (node (lf 1056893) (lf 107763145932836) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 1044926379995136038) (lf 2483200005)) (node (lf 11611185285) (lf 981891932828155950) (lf 11611185285) (lf 11611185285)) (node (lf 43435743043599) (lf 8855401011470265925660) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 16376127604) (lf 16175194347) (lf 16175194347))) (node (node (lf 11611119761) (lf 3514795) (lf 753744) (lf 11611119761)) (node (lf 11611234469) (lf 963886874261880867) (lf 11611234469) (lf 11611234469)) (node (lf 1540295949585891350) (lf 7822239236948668891180) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139104664461525) (lf 747672311108517896) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537345173) (lf 756694357259911184) (lf 1044942872669552708) (lf 10537345173)) (node (lf 16711688375) (lf 9150359758868735950864) (lf 16711688375) (lf 16711688375)) (node (lf 1925349) (lf 7822347331036307374138) (lf 1925349) (lf 1925349)) (node (lf 68727732084845) (lf 9932603412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164998020239958036) (lf 963877533110681628) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1614019) (lf 9297942723055982067736) (lf 1614019) (lf 1614019)) (node (lf 16712016103) (lf 122604674056200) (lf 16712016103) (lf 16712016103)) (node (lf 3187075) (lf 90165322678308) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 882798990016872490) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 981891933365026870) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 9297933724652820332584) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 122608700489796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956871) (lf 3309933) (lf 97862709379122) (lf 9731956871)) (node (lf 131403384938639) (lf 1117024659922944112) (lf 131403384938639) (lf 131403384938639)) (node (lf 136353804877976) (lf 9298023798844391161900) (lf 136353804877976) (lf 136353804877976)) (node (lf 16577880279) (lf 127552476479496) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 963877532305375248) (lf 115454895603792) (lf 14429642899)) (node (lf 67624059232307) (lf 9297996761853464100880) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315726437) (lf 8855401031261475225664) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609606975724) (lf 891794094777925652) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826977) (lf 864783498371137576) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 9298239960631389061144) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266891) (lf 14966620196) (lf 8255266891) (lf 8255266891)) (node (lf 3178773) (lf 909817290051633188) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 127555295051826) (lf 9739988966106397196292)) (node (lf 15637749927) (lf 1080966176089964602) (lf 15637749927) (lf 15637749927)) (node (lf 8043744303020015894674) (lf 9150422822457658785832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255348851) (lf 14966030416) (lf 8255348851) (lf 8255348851))) (node (node (lf 1225023081257508872) (lf 3375481) (lf 1044942872669356092) (lf 1225023081257508872)) (node (lf 16308986035) (lf 8855121781696298680336) (lf 16308986035) (lf 16308986035)) (node (lf 1126021967331868826) (lf 9298276000423524368428) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16712130793) (lf 7748515291257270468616) (lf 16712130793) (lf 16712130793))) (node (node (lf 1253527) (lf 837759151089598488) (lf 1253527) (lf 1253527)) (node (lf 35738222026781) (lf 9150566924451595370512) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 8855401042256591503444) (lf 16443547845) (lf 16443547845)) (node (lf 2105567) (lf 6272640672762163413028) (lf 2105567) (lf 2105567))) (node (node (lf 4362346521) (lf 878301994438541356) (lf 4362346521) (lf 4362346521)) (node (lf 1630345) (lf 7600833263271384809500) (lf 1630345) (lf 1630345)) (node (lf 62129722662957) (lf 1004413778718703654) (lf 62129722662957) (lf 62129722662957)) (node (lf 3490079) (lf 93469628776486) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 945847186716327974) (lf 1204359)) (node (lf 1466531) (lf 878301994572759086) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 8043645193033766928412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676909) (lf 14966898758) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 3359067) (lf 13288210502) (lf 1400971)) (node (lf 129205167055019) (lf 1135012670153392192) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916693) (lf 8855419032465845207080) (lf 14295916693) (lf 14295916693)) (node (lf 66528306045013) (lf 7231862342004387381256) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15944596496403) (lf 3539327) (lf 8707755023276515573828) (lf 15944596496403)) (node (lf 11437512784544503578646) (lf 7600815242275805528080) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585337443753263136) (lf 8855301946572114755638) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 114248065300118170422165562) (lf 91269397528596) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14698111115) (lf 783715955829489692) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 8043537104443686584344) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 12818907144) (lf 1908841) (lf 1908841)) (node (lf 8658034753) (lf 115459727441956) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 107763548586026) (lf 10000343173)) (node (lf 30239724216359) (lf 1116999921649516590) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 9150666010240467468316) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 1004418177570586674) (lf 16040943823) (lf 16040943823))) (node (node (lf 1417349) (lf 3260771) (lf 14093615186) (lf 1417349)) (node (lf 129753983303844) (lf 981901280086278228) (lf 129753983303844) (lf 129753983303844)) (node (lf 14430134423) (lf 7084387488397454164012) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618513108) (lf 7231889363602151653384) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408773) (lf 878296495001272336) (lf 9003056050843736145988) (lf 14295408773)) (node (lf 1581225) (lf 7600842263873569800208) (lf 1581225) (lf 1581225)) (node (lf 1925351) (lf 9150666026733141884986) (lf 1925351) (lf 1925351)) (node (lf 70926889558109) (lf 9932767252) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 270363) (lf 1080971123422527516) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 9297996766251510611992) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 1004392886789505044) (lf 16712016101) (lf 16712016101)) (node (lf 3318163) (lf 1062939679261163556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 882798991627550762) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618214931) (lf 9150368779262130241576) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323209296) (lf 909835989198389318) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706443) (lf 3375473) (lf 882803389674061874) (lf 13892706443)) (node (lf 1071961176664227982) (lf 1135043456478969976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278171) (lf 7896161321232462676012) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577650871) (lf 7231925392399170682888) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 1116982327450206224) (lf 1098993765584699474) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 8043645186436697161744) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 9298239982621621616704) (lf 7852630117) (lf 7852630117)) (node (lf 139105000128748) (lf 1044916484390223892) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1826971) (lf 963877533915988008) (lf 1826971) (lf 1826971)) (node (lf 14430101703) (lf 6862945485923151052828) (lf 14430101703) (lf 14430101703)) (node (lf 16846266603) (lf 1004411579561197604) (lf 16846266603) (lf 16846266603)) (node (lf 3293461) (lf 945846087204864036) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9731907719) (lf 3539279) (lf 13288128572) (lf 9731907719)) (node (lf 15637749897) (lf 1135009371618508858) (lf 15637749897) (lf 15637749897)) (node (lf 1744981) (lf 8043645199630836695080) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 134155384815696) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 3506553) (lf 1062958370958917692) (lf 1204243)) (node (lf 133603213598867) (lf 6346382602065745772560) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 7822284274044454305838) (lf 8389369947) (lf 8389369947)) (node (lf 17249018101) (lf 9002893888271801679880) (lf 17249018101) (lf 17249018101))) (node (node (lf 1253525) (lf 927848735823216664) (lf 1253525) (lf 1253525)) (node (lf 68723570860061) (lf 9298275985030361579536) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 9298140914424935563348) (lf 1892455) (lf 1892455)) (node (lf 2056415) (lf 747687703466000420) (lf 2056415) (lf 2056415))) (node (node (lf 532513) (lf 927836092177694764) (lf 532513) (lf 532513)) (node (lf 15637979273) (lf 8855211860285916020764) (lf 15637979273) (lf 15637979273)) (node (lf 13429734148749317144620) (lf 1044957720237375526) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227941) (lf 7748398214159633039398) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3260711) (lf 108862791794726) (lf 286725)) (node (lf 12953329817) (lf 981891932693938220) (lf 12953329817) (lf 12953329817)) (node (lf 50033081278475) (lf 8855220867485170778140) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177963) (lf 122606955495466) (lf 16175177963) (lf 16175177963))) (node (node (lf 11342585993) (lf 3277139) (lf 15570108476) (lf 11342585993)) (node (lf 58827026571307) (lf 954868685058244672) (lf 58827026571307) (lf 58827026571307)) (node (lf 46734814781461) (lf 7896134297435675148328) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 134155384815708) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 3375485) (lf 115454224498748) (lf 10134659219)) (node (lf 16443138213) (lf 7822122127965194256400) (lf 16443138213) (lf 16443138213)) (node (lf 8389369941) (lf 7896161322331974303790) (lf 8389369941) (lf 8389369941)) (node (lf 17249018089) (lf 1044909887320719368) (lf 17249018089) (lf 17249018089))) (node (node (lf 3959660571) (lf 981891931351760920) (lf 3959660571) (lf 3959660571)) (node (lf 11658900736126696767532) (lf 7084252369413516525592) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6912794663) (lf 9150666044325327929434) (lf 6912794663) (lf 6912794663)) (node (lf 1958111) (lf 765702100633337892) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3227955) (lf 882796791798988838) (lf 1597579)) (node (lf 10773348923201055662114) (lf 927848737299611694) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15839346884) (lf 8043708243428550230044) (lf 15839346884) (lf 15839346884)) (node (lf 7584211047) (lf 1826896) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 3277149) (lf 13556645962) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 981897979403911246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443416725) (lf 9298275998224501112872) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028083) (lf 8707601867903835865096) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981046451145187346) (lf 119859854393379) (lf 9002920942854914785348) (lf 10182981046451145187346)) (node (lf 16577388695) (lf 9297915697060171284496) (lf 16577388695) (lf 16577388695)) (node (lf 827459) (lf 8855419040162426601526) (lf 827459) (lf 827459)) (node (lf 16846315739) (lf 93468420816916) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237069845) (lf 878304192388087836) (lf 51129237069845) (lf 51129237069845)) (node (lf 1441222253865320480) (lf 7084324427007554584600) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642281) (lf 891817738707189768) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249050865) (lf 801730897652367396) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 127554758180906) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 864791194952532022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978770998018190) (lf 6862963506918730334248) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 14965932092) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 3228009) (lf 15838576732) (lf 1140973575)) (node (lf 61026049777679) (lf 1080981571400237142) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711868629) (lf 9297996777246626889772) (lf 16711868629) (lf 16711868629)) (node (lf 8121147447) (lf 9127297032) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 837759150552727568) (lf 9002956972751445442630) (lf 3691192343)) (node (lf 2039961) (lf 9297942718657935556624) (lf 2039961) (lf 2039961)) (node (lf 1925315) (lf 8855365002464456196160) (lf 1925315) (lf 1925315)) (node (lf 114852675792889672658419804) (lf 134150351650836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 774711505823563816) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 7822347312344609701912) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016041) (lf 1004410478975811604) (lf 16712016041) (lf 16712016041)) (node (lf 3326217) (lf 7748515306650433257508) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 1098971775352143914) (lf 13356032135)) (node (lf 57727112224777) (lf 927848738104918074) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410819158163) (lf 8855256902879259574312) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 1004418179181199434) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 3539313) (lf 9002956961756329164850) (lf 1187857)) (node (lf 11289920815357227327522) (lf 6420151563962208682000) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12765561280206010400794) (lf 8855401020266358947884) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 13872528070710259515496) (lf 74772159889416) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330320810210796666888) (lf 878287699444989976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 9150512881256066826256) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 9150539936938691559502) (lf 6778560549) (lf 6778560549)) (node (lf 1007735) (lf 945837291111841812) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627507527822) (lf 1116985077504344104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503777927) (lf 8855193845887406506012) (lf 15503777927) (lf 15503777927)) (node (lf 16846250155) (lf 1099000915631702052) (lf 16846250155) (lf 16846250155)) (node (lf 3490073) (lf 9002956954059747770404) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 127554489745446) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1116987276527599660) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 7822257242551085383708) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091621) (lf 14966734898) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033287691) (lf 3424597) (lf 111063828348996) (lf 5033287691)) (node (lf 90068884532266470469812234) (lf 963877535526600768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 7896161319033439420456) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 7231790284410349322248) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 3506557) (lf 115454895603772) (lf 12013723795)) (node (lf 134152365310100) (lf 9150287701274697891856) (lf 134152365310100) (lf 134152365310100)) (node (lf 12839492372788973043740) (lf 9298113871936450363438) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615731) (lf 90169885884436) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361555) (lf 1116999920173121560) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 6346436649659320827928) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 122606687084582) (lf 15638257831) (lf 15638257831)) (node (lf 2105473) (lf 765702102780821540) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 9002893904764476096550) (lf 1409359877)) (node (lf 11611218085) (lf 954870335063883822) (lf 11611218085) (lf 11611218085)) (node (lf 44535523106831) (lf 8855392004271011168284) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 15570821224) (lf 7449927759) (lf 7449927759))) (node (node (lf 1417355) (lf 3440993) (lf 129755928952906) (lf 1417355)) (node (lf 59927477723179) (lf 1117005970372755534) (lf 59927477723179) (lf 59927477723179)) (node (lf 47834326425623) (lf 9297942734051098345516) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028069) (lf 6567788562548890320904) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876947) (lf 734172510832263184) (lf 945863680062013508) (lf 10268876947)) (node (lf 1499289) (lf 7600833256674315042832) (lf 1499289) (lf 1499289)) (node (lf 876611) (lf 8855301948771138011194) (lf 876611) (lf 876611)) (node (lf 16846119099) (lf 8560054943508725055508) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 927848736091652124) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 7084333434206809341976) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 105012487913480) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 17248952513) (lf 882795691481989156) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 7231925411090868355114) (lf 2617319431)) (node (lf 100617059360903) (lf 954870335600754742) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 7895981175048344272936) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913489) (lf 909834889686761540) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301723143) (lf 3195245) (lf 134156257230956) (lf 5301723143)) (node (lf 96218744414351) (lf 1117012567442522202) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745049) (lf 8043645201829859950636) (lf 1745049) (lf 1745049)) (node (lf 16712130803) (lf 9127460872) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 927831143100301328) (lf 945866978596896842) (lf 10268893331)) (node (lf 1531963) (lf 9297978747454954586128) (lf 1531963) (lf 1531963)) (node (lf 1597603) (lf 8855392024062220468288) (lf 1597603) (lf 1597603)) (node (lf 114852675792886373586534460) (lf 7748434233061047418900) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 878301994170105896) (lf 1319063) (lf 1319063)) (node (lf 15369674949) (lf 8855392002071987912728) (lf 15369674949) (lf 15369674949)) (node (lf 7315742795) (lf 1004393987374891044) (lf 7315742795) (lf 7315742795)) (node (lf 3457297) (lf 9002893903664964468772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293831) (lf 3342663) (lf 11946033202) (lf 22541129293831)) (node (lf 92919941079177) (lf 963877535123947578) (lf 92919941079177) (lf 92919941079177)) (node (lf 133605092909203) (lf 7600896320263237877800) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663525096) (lf 115461539381328) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1225023080250851336) (lf 3309941) (lf 107757508788284) (lf 1225023080250851336)) (node (lf 12282388627) (lf 7600743184681767469072) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 9298140892434703007788) (lf 120410684874907) (lf 120410684874907)) (node (lf 1693423836756607080) (lf 1062924286098374664) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1261025489527668744) (lf 783715955561054232) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1126004372998013082) (lf 9150539902853831098384) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443613413) (lf 9150666037728258162766) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 8560235087493820203028) (lf 2105595) (lf 2105595))) (node (node (lf 4362346525) (lf 783720904101576748) (lf 4362346525) (lf 4362346525)) (node (lf 15637995717) (lf 6715389547731715719196) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930667) (lf 122606687060006) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359007) (lf 8707908128071660404772) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 7231925408891845099558) (lf 1335429)) (node (lf 1351843) (lf 1135001672419401772) (lf 1351843) (lf 1351843)) (node (lf 15772377291) (lf 7600923335263932383260) (lf 15772377291) (lf 15772377291)) (node (lf 16175177901) (lf 13154902084) (lf 16175177901) (lf 16175177901))) (node (node (lf 9814001136677396004875) (lf 3473751) (lf 127556503011396) (lf 9814001136677396004875)) (node (lf 102815948431499) (lf 1080971125838446656) (lf 102815948431499) (lf 102815948431499)) (node (lf 12544308438262509764628) (lf 9298113868637915480104) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528306159701) (lf 6272631650169745866760) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161436819) (lf 3408255) (lf 1099005860212703292) (lf 14161436819)) (node (lf 65424633258007) (lf 6715371526736136437776) (lf 65424633258007) (lf 65424633258007)) (node (lf 193522637176912) (lf 8855274924974350483510) (lf 193522637176912) (lf 193522637176912)) (node (lf 8255332411) (lf 738671708923527188) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627475) (lf 878294296783290396) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 7084306412609045069848) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1004392885984198664) (lf 16577781927) (lf 16577781927)) (node (lf 8658067521) (lf 108862657576996) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 8707908129171172032550) (lf 4630683653)) (node (lf 15369347237) (lf 1080959579020197934) (lf 15369347237) (lf 15369347237)) (node (lf 61028197523471) (lf 8855419025868775440412) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194343) (lf 16376389748) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286289) (lf 3539297) (lf 15570108496) (lf 1286289)) (node (lf 130303739125925) (lf 963886874261880899) (lf 130303739125925) (lf 130303739125925)) (node (lf 1540295949585793046) (lf 7896026213243641315372) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16980549861) (lf 8707610875103090622472) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295441557) (lf 756683906732064784) (lf 1062957271447470148) (lf 14295441557)) (node (lf 12282306713) (lf 9297933711458680799248) (lf 12282306713) (lf 12282306713)) (node (lf 1990885) (lf 8043735281518988918842) (lf 1990885) (lf 1990885)) (node (lf 68727732084797) (lf 107762072190996) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361557) (lf 981874339434151964) (lf 10537361557) (lf 10537361557)) (node (lf 1630403) (lf 7822239225953552613400) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 1062954524547579912) (lf 15638257833) (lf 15638257833)) (node (lf 3219847) (lf 945846087204700196) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 93463857561642) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 1080963977066709046) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618231379) (lf 6715398561528040243240) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 1004418178778546244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3342701) (lf 1044932977064640562) (lf 11745239183)) (node (lf 855780147877691534) (lf 1117024662070427760) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 7822347323339725979692) (lf 1794139) (lf 1794139)) (node (lf 16577880247) (lf 129751499767816) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 981891930814890000) (lf 1098993765584617552) (lf 12282159239)) (node (lf 33539064422427) (lf 7600923328666862616592) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852597349) (lf 8855419045659984740416) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975724) (lf 909808493555843092) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269911) (lf 927848736896958504) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 6346436651858344083484) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266859) (lf 1004400584444756004) (lf 8255266859) (lf 8255266859)) (node (lf 3195157) (lf 7748542328248197529636) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061023700435124228) (lf 3293515) (lf 129754318340146) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 1080971125435793466) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929188018558074372242) (lf 9297996775047603634216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 129755190755408) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956873) (lf 3424633) (lf 1062957271447273532) (lf 9731956873)) (node (lf 16308920467) (lf 9150269686876188377104) (lf 16308920467) (lf 16308920467)) (node (lf 1126021967331803290) (lf 7084369475098456277038) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16712130793) (lf 882780299929878536) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805780629) (lf 878304192119652376) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311931) (lf 9298140877041540218896) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547813) (lf 9298122900026426048596) (lf 16443547813) (lf 16443547813)) (node (lf 2105535) (lf 91270471270436) (lf 2105535) (lf 2105535))) (node (node (lf 270361) (lf 837764099630121004) (lf 270361) (lf 270361)) (node (lf 15637995657) (lf 7822194192156302082076) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930605) (lf 122606687223846) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522847) (lf 6567806593440074252326) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 91265639612454) (lf 1335431)) (node (lf 1351717) (lf 837765199141748782) (lf 1351717) (lf 1351717)) (node (lf 15906463941) (lf 8855301932278463594524) (lf 15906463941) (lf 15906463941)) (node (lf 16980484269) (lf 13557555274) (lf 16980484269) (lf 16980484269))) (node (node (lf 1663115) (lf 3391835) (lf 13288308806) (lf 1663115)) (node (lf 6862972516324592599178) (lf 1135014321366990912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704470319301) (lf 9150566937645734903848) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250681444) (lf 7305649318299359805448) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46730922074131) (lf 107214061027363) (lf 9002902928456405270596) (lf 46730922074131)) (node (lf 11437512784544503480342) (lf 7822176171160722800656) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 193522637078560) (lf 7822347328837284118582) (lf 193522637078560) (lf 193522637078560)) (node (lf 16980599027) (lf 747678906030800916) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 878297595318222876) (lf 14698373275) (lf 14698373275)) (node (lf 1441187619047702560) (lf 8855193843688383250456) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 66528037642343) (lf 14966390792) (lf 66528037642343) (lf 66528037642343)) (node (lf 1056881) (lf 11006607396) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 111062083518506) (lf 11074084997)) (node (lf 30239321546759) (lf 1135002774548742190) (lf 30239321546759) (lf 30239321546759)) (node (lf 113813078204559) (lf 9298239962830412316700) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 1062954527366152242) (lf 16040943791) (lf 16040943791))) (node (node (lf 1417373) (lf 3309923) (lf 127557442535506) (lf 1417373)) (node (lf 1433647) (lf 1080980471888609364) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 7600896322462261133356) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 7305676339897124077576) (lf 2023543) (lf 2023543))) (node (node (lf 7822122132367603810436) (lf 783715955024183312) (lf 9003074065242245660740) (lf 7822122132367603810436)) (node (lf 1581209) (lf 7822203192758487072784) (lf 1581209) (lf 1581209)) (node (lf 1990887) (lf 9298239979323086733370) (lf 1990887) (lf 1990887)) (node (lf 68727329366109) (lf 115458653700116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 1116982328255512604) (lf 270359) (lf 270359)) (node (lf 1459221260487139394) (lf 7600923333064909127704) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638241449) (lf 1004393986301149204) (lf 15638241449) (lf 15638241449)) (node (lf 3326211) (lf 1098968476816998436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 9002893906963499352106) (lf 11208351879)) (node (lf 1384489) (lf 1135014320695902262) (lf 1384489) (lf 1384489)) (node (lf 102158438002440724053245970) (lf 9297942731852075089960) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132188991568) (lf 108864469598278) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745222791) (lf 3408241) (lf 8707746006181656166450) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 1135043458626453624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 8043735273822407524396) (lf 67626072694859) (lf 67626072694859)) (node (lf 9150697582724241866934) (lf 8560090965708674318344) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253401) (lf 1116999919636250640) (lf 9003056058540317540434) (lf 1253401)) (node (lf 67623924949035) (lf 8855301925681393827856) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 9298276011418640646208) (lf 7315693637) (lf 7315693637)) (node (lf 140754468897004) (lf 1098959680723976212) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1237135) (lf 981877088682983464) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 7084306414808068325404) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 1004413778584485924) (lf 15906726091) (lf 15906726091)) (node (lf 3326229) (lf 90166128148516) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11342520455) (lf 3211601) (lf 13556596796) (lf 11342520455)) (node (lf 1044928033423917192) (lf 1135014320964337722) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132995625029) (lf 8855301938875533361192) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 122609640112210) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 3539321) (lf 111056043720764) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 6420169578360718196752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869853) (lf 8855301942174068244526) (lf 6241869853) (lf 6241869853)) (node (lf 16712114409) (lf 945830694042075144) (lf 16712114409) (lf 16712114409))) (node (node (lf 10805780617) (lf 954852741401444376) (lf 10805780617) (lf 10805780617)) (node (lf 35738221912093) (lf 6198808653873847435288) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449944167) (lf 9150666041026793046100) (lf 7449944167) (lf 7449944167)) (node (lf 2056383) (lf 747687704271306788) (lf 2056383) (lf 2056383))) (node (node (lf 10805813401) (lf 954870334929666092) (lf 10805813401) (lf 10805813401)) (node (lf 1908873) (lf 9150359765465805717532) (lf 1908873) (lf 1908873)) (node (lf 13429788193594314407980) (lf 1062972118746890278) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260709) (lf 765703202292449318) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p37031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf12961c12b25833c241e2480b91f2202a95fc835113322d444c483191f220c295ec63b0ccd4aee06b92b9840a03ea95bc6a1256b0f14959c86111dd3c96080927e9e433c8479252b184060ea2103c20707514abe3ee88ee85ab1e3416a81e6a55b019c2cc83eaa557037c06d802a878b0eb41e252a98a82008412c52a78f46146a952c7a30a12048c94391ff253940a61ba92a49e471c8c3ac4477877611da790cf211e4612448144f218912121479052a58a1249e2951c39b01ae4652950c217007e497494fc53304714a760f783752537061c0d752998922122489848938f364a5422b889d113e245448588ab1126146c0df84b4a52f1e6c284928703e222dc0d787ed90ae1fb293cc1fd24f14a560c6871b2527115c27452918e4a0daa947c29d06d5493e9278fc71e22120c7e4528d8c6e18d42a8528b83e214243cd851b0dce4a2645788f791f223da943c1f10a12146a942cd4f1aaa115c6ab52838b1e17222bcc05b007a022a024c57900914a063b887790ea949fe1d6803702523c241e244778d1e11da93ad2751381495692a8c2118260dcc5ff51118f4e18543ab4f259e4a40cc243902e9b9b373474184871cb53d7e7af9111090e43e293ed09b1e8e121c8614477822e11da93dc9e9131e01cc4af52798f46146c8f2916ea4ef062422b84e6a4eb2a6c1ba8a7aa4e70ee42f48550a4ab49546698375198949c602182bb047149be2a0802104b50db61cb836ca4db00fc02d808aa4d7043423c5269803200840455267a4b24972932c03d027e498e00e808aa4c3144c26a525f83360dba92ec05b04b5496e288851308e549662cb85930f19495e148836a85d30854174525586f20dfc69852538776043423b52518e4a0db2927d24f1e2a11fc78b524f891a121c7f251d78f4e475a926c3bb08ed492e46487c591521f12924d11f224e10ac896517f8432163c12b481da2fe2072923c0c905990dbe1cb836ea48b0e5c392836ea48717a405382a485bb0e6c16e52418ab216aa91fc6430c7e15421e0c3ad078148f62ac83c4a4771e4c3a548158762176440a9236a4730e5c340868506d548de1098095051d0f1e2af83c690c322a443047dd91521f72784c8630fbf21243ef4049809208e2781cf031e12121477b47318a7a14fc39851778b3245da91ac77b0efa0f7422052338ad2163c8fe52318f521d6a917c45103f648b6064922b91621f3e47187cf01e148a6315839301920b2a46fc9091216237a913c7a907510e963ca838d03fa0e041d243a38f2e0e8a912c79f08a21472911c209075148861d6855f078547162ae80312389460e2ae9182a43f47f43d2878ca43b0edc28a851307d520964808824a437486c2b28561227d486e7e6855d1f9d48667ca82612009485e08b847a863b0e4418e407580660f0c03a87c38f86216a90ac56d047147861c691e0a42700cc1e15211876e018407183eaa41f0c848bb520d8ada482e15a9209808608e2903c51302aa00ac0c781e6a40b245440e52039e1e098478e52018a3a06b48ffc8ad0fd3242c3f451fd8e421c7c2a851fb841247e606b80faa3ef3e6c80482611d9d08e610b823884b3086412c5177843245da8fac56b0e0217228f9c7230eb547c61db820901f6018406c83eaa3df062427551ed8c561972222c51501c611128f5c72708ca13d28f4c1fd23c2479e28e91e590a622ce45a88b2a3c70e448f0c1fd074d477e1c8823d0c560b340e3831ea3bb01048c5802aa3b71c6c0c68360a3b30e5c39691d78c6a1e328dac531236a18028eac491020204aa8e9c55b045547462c3805507b5473e13091cd8452472e03b91c98ff61f0e48187c2a38f18ec33551c5841e470e158822ca38323443fe51bf841e099c11551bd912224543f051bb84ce08a28dcc7b510b146de29891b5919a240445c51b38e7e123c35151b18ca6173c2fe51af821600aa8d6c20f055608b28d5c0c1036e06e40f351a9878618048d3c85d11a323cc46847b98f7223b4351487190e2240442c51a58ac600dc24883c6a3471224081812aa34307c40e5851b0fde2454455519f825646763ff87db91b61f6a8cdc1490d8a05b437691998fce22d447e51978c7219aa8cac63b05b9464e1c881470d8e0c7c382c6ed0deb20bc48a88f48cdf027406046038dea1c143c645ff8b1e09d4191806304b5148e30185230bfd19a633487730cdd46462e78600a31f1cb41b5518d8a5216a28c5c109020e079a222c645088946261cd82da90ef145432284488ebf0abc7c7475d8eba1dbc3af40098012000c43b486d8a2a1112413c8a910d9203e413880ea2ff245446e4865920221c23dac7b510c9001e003800522fd461e432890111854616480880e90cf219c43951838e821802443c7b9110d46060048001118b160c1ec47b78f6e23128bfc3510cf20baa414c7b91051219e3db886690ef173c2064815881a1ef440a48279202233216bc39b05ad1ef63de8876900b24044024811904e23cc408517d916245ee47187ce82ab05540ac802a82a3055c0a9802a829f05440a7802a87530e541d451798cd615a4336517780ce096a8bac511082211128b9c203075145c60e481c50e260d8c3a68839122a241a8b7c38d074908a61078228a2db1ddc3b7819306d945ae8448653210d45a683b865320e9459e02f806303cd459615782b11f09) (ReplayFast.packedGroup 6 0x4e660c393978e260d8a9cac5e105414e463cb9390a7271ebc3365391a2de1d3446d884ca71f1e9c989538d85060d8a9c5d2ad0822038406e84f308ce00aa9c4c723270f06549945385a612196a9c1c51f27034b240b652ed8f3e4bb4912537f85ae0b7431f82a4a6fb184c9a4537b9f364de62b3937780720efc9bac22b26e7200c431517da2fa147a9b8c0c9050603c4914936fa40a1f329b6d16f26d74c1c0b6443b81a210ea9b4c50b26c54d9e39784f8a6cb021c8fd536383e211449129317116207143e753618d9a4d7e0a684b6a6bb061c28581f126294d6e22891e6a6b345bc9abd31b01e14d4e3949352a6ab035407d5353832e0bf41b8535181ae4d3e1489188a69b067c27b534b8c2e4d262e28668a68f1d349a2c7ed122147a62e291e8a687036407d5341831a1c6c1b1533f831a13aa99ec08525714cee1ef8550a673016c12c51b9a3720f6299bc2ad1fe94cd6976851ca667163c12c5331829205b2997c19509ed4cb60c4850526571c442755329882213da98bc1f1262d4c9e2088444a2e31c4c3a69171120e4814165532588224c8e0cf872f09ed4c861ee84428cbf048c0d746598cbe1d8c32c531f83de4c763d0916ea6371f44429531981ae462235ac6190d6a1d5298bd225262b47fc0d853138c26465a411c8b310454c4606b92faa3cf1e8c8f3916ea61f238432e46a5a5661a92986c72309ed239e42a88e6a6171ecc42c5309a5fe147a983c7e710a54c160c4871125254c0e314865ca603147497fc8b311c94bf606b829125f718ec8c452f98c8a462297bc63105994bd62488e8a8fa703cc3e9865ca5e7221c42f52f18e2213a2977c51b25db1d34975c8db11594ba6912917d01e54b9e1328fa0a35305248d452e587864b8e43087f2a5c322ec45552df8f9222aa96ec05700b2079a96dc7bb0fe54b662b485c8a5af072c45f528f81e2196c3e9c7d311cd499e31c8446a4af00ec06092478036022a91ec563256d14c646c8530a46715a494152138c7219928f7c71123dd480606580f2a3d318e433651e39f2a158c7d251d78f2a4756285851aa3a7121479b51cf829246828d9c617238d46b631d82d8a3573b5c2af8ec8a3531f940b642d587360b5248ec0412355246e1d691a885b7086416d48938d8a224a48cc21924cd245e0f8920080eb0eb403a49158062473a489c79b0a35242e2ae91b292130e348f4490587364a3a481c03324791c8639091d6902b025440a49018726491a47cc39b24ad23ce10c923287470e341d143c7875a0f1a476c3ad2425238e3d7866a918b0ebc46248b58aca46b2454c20f23a522863d191e290af00dc8ea4225841e08921d3c38d074d0b2e1c982ca851f084c14743db875e0f6a18fc391063d09161088244848f084412342cd87260b32206c3b108190c6e1c8831a86330e4418c42c987260b22115c20f0455089e1078226845b083c11642eb842a0baa173c21505cd0e861c683a0873f0e341cf43c3875a0f0a1dfc3ad077d117e1d9845e87b30ebc1ec47ef90ae1fba42ac85710a920de42b88368fa7215c3e941cb916a072a3f5c8b50fd5212645a88a08fa322d43e847e7916a1f9a007c849001d200e42488028f8f21243e3482d909220b23ddc8a90f75222645488888f7f238c3df48e191c6238243dc8e310f5208647188209037238c40d480d91c62032447c8f9111d225647c8894812f242c04b48db9216242244fc90b113d2236485888c9077242c41d48199216206245dc91511751f2648a87c8913b245444e4891922a224243cc91510f120e648a8838905f2454417471d91b61c7246cc8db11d9229e46d88a6908f236c42348a591e62292440c8f3110121d64798874908b23cc4224633920618ca43fc90310fd1fde48087f68f6724043d948839202220a3b6c91d0ed9230648b876c917f246c3b648bd92321db245dc9130ed91c76482871c8c6723643194531917a14c245cc8bb0a611fde45c85308feb230429847f3917e14c20e5c7f503951fc63f981ca8fdf1fdc0e547cb8fe2072a3e4c7ef0395025e3e480968f7f1f2c04b400f8f7e003a3ddc7bb001d1ece3d9800ea387083c2ae91c286c30e3c1b04363871e0d8a207c3b1081d102e1d8840a88c30ecc23052a783fa4a9a950c26f25414a461cb9290a4db09bc936525d84324972939c21b24e549461cb9250a4d70eec935520f8b32483a912c1fb24494b563d191e0a46f176491b52178d1e485a8d2c3ad2349476e1c791daa3a30ebc8e851eb8a2247aa8cac39b2329463e1cb918e85b30e6c16c42df87360b7a224c51508910a7e10d829e8547086c15142a184360a82278c51109e110761dc841c8887145422144418a2a1102223c515088d0ca61cc832888e70eec2394371872e0dc21b5c39706d50da61cb836884b7086412d42578432095a12ec21904b90a9610d82a488f70eec23d4475877611d212ac21904a9130e28984c2a2e70e5c8b942ff843a0bfa153c21b054d0fae1db83ea88f30eec23c52ad8c7245d227cc51109f113d628884f489e7144427944f78a2213da938c3b7255949be2b99270a4b70eec92d52438436490a2a7c54f24dd4b4e10192268bff08642ff52d19f4a12447ca52cf8c7619b2966c0fb00be0962965c169259322bc3f2c8f90fc90b6e12a825b0b260b6a963c2d701be035c04552c5806e)) (q (ReplayFast.packedGroup 6 0xc002828f10220baaa58c3970736528aa57c39707364e52a56c35105d552aea53822aa95322a4a53c801294b21841e152bfa57e4e62a51c09d053d0f6e2c1805107b5528601a8129233a08aa920c5832481527e33e810508bd527646c87fe8d4319e4350549b87320e6ca4cc05b04a9525e1c7871311755256417884aa6b307e49ac549380720efc9b9d37304514f0610d821905b11a3634693c0a9231c4c3a6429380564aac149548f806a08929e2c0d1278952363b887810ccd522e03c9489a39208aaa43c04f006601e43e183c0a90b1b140a4879b03ee05a43f087e7112223f425b86ed29070f4ca40c59d080151fe0cf872f09e950de3ca9436a8fb034c06a802aa6374c6c1d34361830e1c4c1b0547b8c3e1d6aa3cc6db065151de3ca84fd0a394fb60fd844d27d951d61e484a8a7331b340a6831ea2e70b749bf877322e5361e1c282832731153e06b854f1b0e47eaa39c50b036151c60a486c5096951be418883ca8db0b84a35c693061d51a62858c96a8cf142c9a354658ace0f129a3c37d268d4d96a308837906e22da2a7c32b26ca027410d80d704120ea43b7877305ba153c8fd803b00b64974015853d01720a940cb946385e60db28eec09d0436477298ac1f1031213fc98a851aa67707c499d5461828e1b1c18f545fa8ba33bc27f8c00a8bb13f42858bfaa607169c981545b82b6130aa2cc7112669514e0fb816ca89f1b1437453ff828e052465b5383828e46ba088c1150222079a8d7c79b1e0307dc9c14d87a3120b5c321833d0656497269ec3970326079a5bcc0e10c723c025bac195082e13da5b7c76f0e521cb48bc855096a707641e9843f09661154279481f8f3e17dc38884fd0e991d8e5bc8451016e1d8c9be80bf166a2d9c40f8d3d16a64e245ba875d0d722dbc27d833d16c20dcc93c4d3d92be2574392819324a21d6c3ae86850ee6111c43683df08261adc2a8481f96f24df405b8b67271202fc59a80dd01c2038ca27862b08a20764061895d12be2dd440f8b53235e494240fc2830596207c41d9459067a2d825bcd37d016e2d9c56a8ad716f207640e880dd01c206ec05d813100552de69be80b716ce2de405f8b352712361c56b8ad5015a02ec69e881707c200ac0c7942705e6494269ec1fb1a2635bc9eb8d3d28a60cf46ad4d6f854618f49ff47638ec64df405b8b6796ce2de42268d6e96cf11442258b668ec74df405f92d3016e1d8a40bc64501c6111a3b1cb350bda108c056844510364f5c40b8d5b0ec62de240bd44f08a22d8440b8b52966b2cd4678476383f211446898d3d01921d8a8d7c1d1037602ec8d7545986e60a0c9a054578ee61d62a2ac1fd28a70a0c1b9871b031a0e7c1b1883b1099514604e881aa89f11445a24b3588a22cd2a26c08701f5206e2f082a2902f18ac1b982830566205c40d920510a20b2c0e0931ca89707f41cf476385060dcc15988171036481442882cb0ec645baa24c19324a1511e0fc92290f42481442583a6a83750940cf934d06dd4cee0c3871b09fe0d8ca0d81b08d6b0f24391841126521ad4278842703b21194304933b0885237645d88dca7a31e4c0fd84510a0e4f42a22c0cb03da113491593a4a40f064c90353e98f3e07ec9f4544381be093c16e53d9a7b203c28bec1fb22fa03caa20c03b01814b7e0a492df0a3d50b6322942ca87f0b5c0ef8328a87b1c443a6543b8a0e07dca1b543991b6207aa1bc51b25d61d2aa1ac8370ed950ce23d84a8a2e30a0c8b853358f2a4cd2a18d2ab05b950be1dd83b909e550b607182dca857064c0dd5429838e03caa13c44524864be2a12c419033a13daa0fc411283d508ea0c816ca84306640f3541f8ede1dcca0ec4f703b221b29a2d3450361506e3f58840a68f061c3899347036150663f287caa82f0104337541580820302149c2932311504e0c484e8a823076427b48b98f6e22e297cc0e325f1503e3db885aa6d74dac1d3540d8e5a0a641b753c3872e4f0a96ec03d25ba00aaa05c179007a502696e808aa80f4bac28d540583b203eaa01c37f27dd50063f2884f074d4ffe2f4886ca6531c8c99453fd87c2110a777ceef204609847de53d583e2048c9ea9286a3cf07f48f3534d85460a7c2f4934ca7f722544574f0187c2111a759cf011d46098c75953f9a486109a9fbc12303594fd644f88aca7e7115c27253f180e603ca9f7d16f03621fac42953ed819603c29f5d37307894fa631480cb251d4f9e85c82b11f354e769d08291075207340e8939ca69f1dec9a753e583a20ea29f1c8911156147a9f0c24f05f200aa9efc7af2445481e1489244816302c49035397830e4e5a0c8c18f032200aa9eec19703cd4e5e1be9396a7b7051c0b652278412489a9ecd17b0fe1237646e865aa7af064c92253d5a59205ba9e9c7710ef21d6a9e8d39f24494f3e392875aa79b1e5c1bb9358a797184c3ad53c9850640ea9e3c6d50f194f163188438a7871ca41b693c18d121e329dfc203277b1ebc1d453bb8c620b2a9dcc5ab276f1edc3fd53b590a64ece459851e8f7b1ef43f953b18bce0a9a9d7c72d06dd4eb6064862b251d4eae0c3837503614ea61c183a2a6bb0df49ae53a7819203c29d2c50b0f2a14729d1c7a9040d4e86148876f0ee60dbc0ec934ea73f22c4470917b11564814064862b23da240413280f2a73b4d3c9cdc77b06dd) (q (ReplayFast.packedGroup 6 0x503ea0785a8aa23044424d924caa1f0d3c152550d80aa0912a85c58f29c1542639184f0aa0f057c26a4175830205d40f35503832a13e2444c2670cee041444494d4a9df160c02883d89c37160c70d54cd88c2533446254e18642096aa6fc7250ead53762c185aaa9b71de43b894d98d6e1d5aa2dc6dd28b52116116838b108a1ff2120c10505d609041164525806a0d44080828f1026461441487f905d6149411652f3a5e60f12a32c03928c95326175885706fa1a8aa63c82d0dd1090641287f8847f084411f824125b54fbe0f793ee9cef159c01c8e76a9170414a4554b38ace00e411654ab8ace4fae01c93eaa91719f42304e7b9cf6384a9e6d4cb117d39ee6e98e7b1c2d003600682ea9cf700e42b38e7b10024dce43092b58ace00e41e14e7b845a0aa415594b11c0539de15493ea9ce71744300482d90aa23fa3fac2eb105a1fd2737c1f5074d397e3ce8e5d8dd223fc729c855074d393e3ce83a69c970e0c6634e3f8bda0af270fd2b50d45383629a8e0b8a8a1af26f4c4d908c1372e0fc93cc9b6f1ecc3ea426f84de23543004daf8b0a4b8a6d5c5d10bf9369e02782612915368e01c94aa84df21848d2400988460af2000cdaf001209bc00080392a0900060008e4f04de54242ad8e4b11510006004826f2a12156c6d18e77044e1fe440087b510c2000421283c31ca5368e13795090ab6543c6d1803104521fe440087fb0f6a1f143db8d9a9b47002413795090ab636ac01a8da70002368c4374da79b4e37a41cc839b1c7e36dc6e5805b29de14fc12e4dabaa120024137855b0452200443083c32a09366e2c180510b5201dc22783d8801309bca84855b1bd2531c1cc839b1b5e387ca6c800900b6097429e94dd1c4a366c2e88e0b2952232c6d1c803044d366ea84865304de156c73740099b5e387c2f6800929b209bca84855b0842368c1568e171b36536c4544da38bda002413795090ab608a46d58e0d1b45387e13795090ab637a4a638e1f1cbe397432985cf1cde0aa415694c31c1539be1138e65a38217f270fc26f2a12156c71294a91196200c11385ed04de537c6f44e1b80a2386a6d3c26f2a12156c107877f03b6387c6d39373084213dca8783af0b0636bc11487f90ffa1fec46887b7296652a47328e730b9e46443fb87330e7e19c433e8e7b1cde15d424f847309921af2a59d5031b4d36bea84826f1bd2097c1338daea953160ca53c6530b514dce7278da6a30301dc92585a89c9f0ef4727826e9c97200443083c31c2d369e6d38e169c1b54246f494c71c96160c137855b04ce014411487f910021fec3da87c50f6e0f6403b85a9089e394a6d3cda71c3e09bca84855b2302099c9b98e0ca303369c70f826f2a12156c6f48dab0452097c6d7d49b1b3936ae13795090ab6529a6d3ce1f1bd2385c6d3949b04be09bca84855b2951369e70f8e171bd20aa4a61826f2a12156ca6383c310b221948c08da71b360ab46db84231b5636bc04a85d9085610328c0c8631006387c137950904ce22a270fc26f0072387c70b826f0072393e6f484250842537ca824e1f84de00c401c95090ab637a470f800110de200c113825f293610946d140019bd25424137803129c200e400094c7084a392c2118e4f1c36394a70fcde92a1209bc01894e10072156c004949b04be089c3fd87b72a165412004c26f006200e4a848de9298e368c6d38db7084236bc0048daa9c3710ac1ec4e0d84de00c41e1486786a252ca138c42108010026215800910ce4602137d5072a0a383412f950704e237a4a638dd304de38bc70d8e171b3a1084028950d1c4a387c461842b2991543e6f494c71c3554362c1950b8aaa16a43298e24a99f160c2d44e0d9c1a374a94fc867081938367068397073637a41cc82570a7a095400d82a71c053836a848de9253e533c13887890eee0aec3338e0d0eee1dfc3ad83971c4a38cc7098e2b0ca60d443a28d3eaa1309c471755079bd2541c1378dd2a95b19e4a5655079bd20ef413894c70801541670b9503884a38caa80c683249953fe08191a30d461414230427187f209c26cac745298109c670b94ff0ace0e646f4839b22fe09c413b8d9504be52aaa7fc3991bd20e6c8bf82711ba5365601c80331b2953f62a282a6a9f700cc1e287c300ed53e6a538228a9ef1ee4435529f87320e6c12a801107320e6c94f8256a9870e5c1cc839b0542530c14f54f58f8a539a137c26f293553ce41887caa9e306a4095487b90f6225aa77c3970732042c17f54ed8292513ca75d19902d153a62488f24a48300e4920822aa9cf014403c52418ff61edc92054cf872e0e641cd825504ae0074a6754e5813a0a9aa71c42911895386a638399073615f42c1825d00b6369aa6fc77f072e1e241cc839b0552537429e85eb04ba006c14f54dd872e0e6c15482ad0542380aa6dc80110c223b2a6cc3970736535e2f480a7054d2226444845ea9ab00c445448b9917216aaa69c5d10fed53462ec840ca7674ecc41a54cf8a7e0bfaa66c88710d54ee62ad93b9115147268e48228a99703440e554c98f6a2312444c8891001531e1cc839b298b1664033825ca98714f400d825ca983158411691c1232152f62b3803929794fae9f5822ca97f02542ec840ea97b529c11654bb906a1f9c0b454b98d061af2a5bc791232552d608b868f05fd17ee46885faa967) (ReplayFast.packedGroup 6 0x373608d8d612ace37cc0ea81dd04ce38a46e68da51b4210846d68db11b6a06ec0d495429b9b0fec70c4dbb88962f826d4d44f1b1f224447a4d619ac2559c7144d61aae61564204803702060f1443187df025638b40d48e149a3f1e6c98a482b9bca06a46ec47c79aca11345b644998932370ca9d8df90f8e498470084811bf51f1e24c8dc32ad6373ca9d8df90ab6083c6f983af08be1f1c70086771a3e37c441583c510b2220c3fb8dfb0b9655c46fa9579291637b268fce012a7637e43be87750a22129421084251bea37ec6ff87552a6d1f1eab984999bf610246f98d1f1be220ac2ac83c510b2220c43284991bf2363c6b08df509b2118429687c7081535862048d1f1be220ac2ac83c510ba234421195711bee37fc2e586530bf21d146f74d1f879212646fc84091be6144428a8df7084237d42158d6309b237ea24cc4091be6078428987830a2214541dd8455242e0ca46d48df1093237dc92d84750a8a008c20e8df50856358468f86cd029a4afc25a4da98a26363c2048559105636a4a8f925b1c0219c495b927f0dc2541a6d4c3c510be236443187df0a2614441dd92171bda126c6fd8e010cf238ea6c7c5130a22040c0808df92a3237b2415c037007255ac6e747c7885637da204c7c71be6520c23e84090e6f144c381818309a910263e38e190e6e00d42ad87c708fa046c6f9845f0a26144428a84911b9a38041dd921708ea496c72080fd0046007429f86710a8a1074736882b05d20c4412d825f24821b8426a8409011236ea204c55b041e0ebc02891bf0ff21ed43d987f7081253ba415d4a510551cde3e38d8f1b521cdc6ed84911bcd1cde23e811b0a26144472284911b9a1cdc7004e4588fa144c2888df11cae1cde136847524b6007429f87369b53363c23e951f0616378a6c7c7c7090e12246ed830b1cb51f1e1fd8df31b1e39a473f8e450906378c6d98e710ab6099c01880511b521f043e387b5119653bca54842b1d02107c7334e459cfe37946da8e750ab6099c0188e870f8e232ca548e449d0f36d40288da99b5201e273fd3751d0e122473f5375891e120c7414e6988fa144c28885152a3e11d492d80230a8a1074734848f1bce36ec73693751cf939a66f28db51cea39a49bac26708565354a77921d904e20026c7c30b08fa487474384891cfe363c6fd521d88fa123c2418e011d06363e6c7925a9c8b10947424e3b90ae142c3514d8f8a7e363a70ec5130a2248726d4c15f1b5137ce70e85150a2649c46f54ddd904a08543fb82eb0b96543a6d4c51309461c0c26a445f8b06117caa783ed1c39363e13685130a22126423a801d0e6f096c197852b8662135222fc5830b0a562422f847d0922121caa5951f2b01117eac485830b0a1604290852b0a26145439b954b0e06363c93883f51b52117c1828dec9b1f562401b85210b06161439b954b0e060f1442c88250b0214ac2be8df31b1e55f46d4845f060a38ea22fc037078a216444188250a26040493f82e902be058418f84d5106a126c44c9581096e117a6c7c311064238ec08082e88e6f562401b93751bba160c2c285810afe148429592b70dca37ac01b83c510be236435192b71b1e144c28a92710e6e22f44188d91060238ea6c8c037078a2164412810105d2518493f47378a2a144c93887371c89363e28985151b2249c46c753758a4214ac9ba55898b061614290852b2ad6370c6ee953b24c200e4ac0954b090a4dd695b83c50b424dd2a4ed49d0455561e01a8128ab0b2174ac1c8d10bf1560628985151bf249c47304da98a2614546d492711b3155fe13394d4aafb09cc92e557b84c6099c6cc55798606370a6eec5130a2a3772abbc09d05454986381926090df1f1c43755759ac6141c6b6526182fa129c9305573861a370aab8c5110a2a55be04f841caadb230c3da91d0a9a7084c2aa94d2aad70c246e155699cd613647404d899b1230faab3c49b2a3d55963f6876c922b013c48a4d8989fe3622ab1c10505d555862159544848b16140278265048946ee2ad91baaabf1784152555d8bb21fda6eec5850b06373c9388ddcaab70ecc2428902aab33124aabc1fd0f460e9caaad1e5254d30c66bd84ff1861554e2158d62aaa31134065917caa9f144c28a85850b0637c49388e4caa9b0f4c200554b8a26145470092711cc555262f08620a70b1e7c9c2548b89b2522aaa3c3c12a37546c431554580aa161c1ec55438a22145421584d9184d487623a925b003a14fc90e554183ee54fe3cd851b2a7b4a24376553b893a5482443c6790d4522160a481f70f2a4b2c28d440f8b9e2214443887510be103c00183c6aa7321641df553789b21cfc6be47b98f72217a256c4ad025154d62a2847aaa67144461984ff1af9246e2af891aaa63144428a84af814e17a420e44ad8fb6217c1e04435895e12b421a843325ad54be00d80c0819f033406787b2aa5b23dc3764e1f890a387aa95c5130a225462957d2af0d454eee06893baaa5354642544d85aa4614726b9c5130a2213f42838d729aef144c2888d7709f63612a93c7870eea199a987d30f074d54963cf8451244a548e97f865ca61f4c3c42855218a261444a8e551f8d06496aa8ec10d08e9546e3ef812aaa330eec90b474f8f2a1d3aa8bcc33185b13f461655158e5e067c1b74bb987060df45dc55138a0e1a6c48992890dd1)))) (q (q (ReplayFast.packedGroup 6 0x146a232c465082213c2b17c1f7287558b62ed8620ac57164420056298326589e176836cac4b1794abb5623a5121baaa2bc77b28ad56be0f5851b115e22b43f287e92b5e05a22c4c5890b9118f6320863cac430bd41b6561f97fa0e0c679561d8f221a6c374561b82b6586ca2d5199a332389ab0dc68f065158661dd83b71406516c4fa5617808204fab0ac3b70985584e10e83bb0d1e1542b08c96b12da1542b07ca0f1422154217dc2fb06d91d860fb812325964a1a377c21b0432549a375c6ef0ec21baab06c6b90eb1580eb018d02ac1707c458155f98a6616ecafc8085099615c495c840101aa0faab04c23d1e41581e05082a2ac0b46f4a29451983ee051c28c56039a021a6c67e560182924db2affc38107455536035954ca80f501ca4855fd8f2a3c02afdc5bb2be557e62dd8668a59b4ce496653eb83ee50ec34d876727d557dea7586e8abeb1e6c28f4519a5961462af9c6110cd157c60ad8328abdf07ac3c8850b2bdb501c3a7557d810a55f2af5c14d096955e6abc937eabd301cc9c155e780d609fa597c45108962cba8ffd1ff0a3521be3cd8ca280ef01441ed886f00ed579602e8442abc71e54283851aabc30bb418755dfa37a05b2aeec50b2bb70e0c93c4655889607dc32a55d985da4942aebc2ed24a257560eb8328aba7051c18e55d189ee13c40cc924ca7671e6c9d955cf8d8a12da9d9c1f7276557363cf851eab97051c0b445318a621a8aa44d4890fc157269388400ab8f046c170830eab8b0e0c65d53b3a7665182ae1c5832771492e028924b299d57060598150ab7f1e243c3878106520d940f346558f3e195428f55bd87ba191aa0cd41902d1569e35d95a6ab77044c0f355b98e6a22eaadbc19f032e11e2adac79b2b6705b48cc86e8ab6300e411554f9807253e22fdc5fb0ff954362c3950c8e0b1c149cc5489905e0c7a44fc89f10994d160c49345287906f6018804f036b522403b41b3836606f40da5565806a08a20b7d565280505ae0b781bf02d556be0e181aeab5b1244a5555aba4e2484416b55a98f3a4db258ecb2308962c729b6c1f526d9569e1e7857aab4b07dca1055a3833e0dc23e1c06704b101ee3e1807aab23018cac855a1809e552aabcc0db2af152563ce81f52929567e2268d46ab3b45bcacdc82d0dd934960a481471a495666363943a8f831f0403b55978d8e051c96b559580b6016419455938f3607dc28f552f802254baac8c32304b5563e019891aa76b07f49da558d80a253eaa4ad461292a45baac5c02f1d39562606788e8ab03174448d557d81b24ae2abcc09d05ad55ae965851ea76b1e8c9da944aa497492c03b55698e364b82ab3c0230181554ea9e851eaa9f1b1c376552d915e1b1ca964cc798020dd4663554b8066552a66cc44d19b1552e03b87c311d954ee944851eaa6f064c1b6552781ae0b5a32ac8b111c21952a92c2d10c8d544e6248c5506ee311aa88c0d72a1f080407d54a58d8e20bca524db79b6e04aaa70c037092219e491e54d982923c02a6ac67902020baaa07d40f0785532e2c285a8a953320c1c28bdea94f0c041b64db3820236caa52c8f50dd1524e05182a2a9071dec3b994d8a8e714dc299832129c2007417f42418cfa0902a2cd5672a210a4e9e0829296df1dec5b752df83ee4b7a9f0c21d27c1379627d8de4a8a31554a53543b8f22544aa10c4fd28b1506e2b39492a7d3113c9f4540383e251ca9f5c79528754f8e397941a9233526c48c4e6b8b1239aa4c2c1f1130937ee0fd8dfa9bbf13fc6ef53ab806a08aa6d6c4831b594b162ac92c49aef1554a544d739ae635da8d8c55523614e961c994caa6eb07e49d35369870a4da29adc1fb26b54c162819304a4ef140c93b531f86fe4c7a8ddc03123750d861be8360a5db07bc9d452bf83e24e92482c72d1209240e1d68902a3bf1b1c8ef52b78572514294ac11b2ad537f606c9266893312646fe4f839f064a5453e837513854a561bb838313493e0e5308a9d06fa26a2786cf831e1a12447bd525b8ab223b2920c567091a4faa915c5630789485e9bf829ea37f105406e8442a33f16242c5878c9d0f142c976431d8d8e0c72742c2912a293a0604e8099231139fe21286689cf31e043bd8691251939d6393819508d613d22f1c5e3083939ae2ed85690aa139a603081e69c8b080406a81e69c830cc41a282569c7b0c0c0dd4e3b800209846ce4e298a2a03640f34e2783ea05a2700c219076e16648fe498589fe146a4c1c983130a15426ffc1ef03f207d4570463d8c7a15426fdc0c908a248ac9124df983e21e8ca0149098f4624226fbc09d054937d63b9877b0ea937b628894209bd318a4a924ddf8312377a6f2d29527ea14626f0c1f1035d377e0f881b09bb307bc9d54dcd8f36513a6dcc8b71b6b215496a4db38cf20ba26d8c79b03ee4f8ca384dad820637a26b5c103020238f26b0c035233e08aa204cd611c3237346f987870eea14542ce84a31ad60144ab98409005e36b42f685550cca389ca548653119235943e2844d00ed36b625195732ace36b42128e789b5b10246f985110a2a10842128e851cd655a4aa94d6b87f6559c6f985110a2a16746d984250842549c6dc8db51b5a36c4329842b09b235aa6e7cc850896324a6e6c30b2ae63584ab38df303aa077408d8dcd1bb6378c2108ddf1bc237940dd882b2a85) (ReplayFast.packedGroup 6 0x98481a570b8b26095a473c8e72d9d4c063cf93010cb5549635c83052a494bfe97f96ceae130bb494856c5a8b61352a92c34d2be2135281bc5932a493fbe2ad805103693e068658f0b9dae099c7d14eb78896312a753cea7206e3fbc1308f0a9d4f3e0475382631d6d3e061338f8091cf239cb625707a63a4bfe47392fea9a30254a685705ad823342783cccb17ee0dd46604f05891611fc7824eb59d6a3a941318f06ae072ff4b80c44b17e95bfe27d8be48d4b1a941e152db80aa4b6a7f4cfe904ca3dfab7ecce10896335ab7dc21b042e0af2b7cd64706993fc62b18ff0ad1f1c2c2004f819f0209947f746478c8e58c2985c0952615191e30980b90c8d595e081848724fd5956a558ec8ac8f0c8418756338aca433a323c6472c6158ae2af85591fdd58562ad85610ace44eaadec0d72599520e2c982589d23433c2488f448c8f10947488646a6ff098c9dc523d806648f2323c789280a58d407d8e2901ae58cc3234e919d22520c21184250bb608149bf96330c8e5a141f994570d721ac4ade4e6b893a5a2a323c5db2c8e191cb478e6b2c554dfe10281d1039e0734055877b0ee61e0432186ef26fe49443ac96572c261ae435885512c2a1352748c42501565b8c2c994830b8e59543e186451d2159562c984010b92478e35894569d27478c2b2856721353a462c982190ef61e041db95ab22ee48fc25c82f12ca93a3eb7c8e8f1d22121474956f9adf212442438f04adf33bf42448ef4adef121c7f341bd84c206f2b79c6531dad520e30c9482a5cf4b9c76a96f31d314b9eb7b92e71eed5bde1338261201d56367cb958d1f295bd693e84890922424ab79c26704c63ab2b78c8d9204319dc351487190e23bb474d82631d6121c64388fbb04ca3de2438c26104ce4082206c87108195bbe7e38f1109123f3ab76ced71d320ab475c56eba1720ab482056e98b4e20b2b73c26703695b96823908705563e82818d09729563e827bec6b71ef93f863bd87730eae520c7bec6ab251936163cf8d849d673acc7f0826504ce3df27f0cfe104c240c2b71c2d12ce15b862b081b5806206d203dc8ed006601eaaddc21d2b755b7e01b849124795b76028804f200d171e2e39630ad3b1a3cb4e56db806a3a3ab6cc55f24355b46b6996d0adaf3e8482382ad21955b5681e82ad1f295b4e8b2904905563e8ab68d03b21120ab47c956c98f3e548a41fc217046200aa410c83f10424eea416c79d105a0e9ab60d6c117fa0dcc6084cb78d8a32dab35c283277537860c484ff1bc1171eb3580d70dde18643c08087257258d421296d30b8e5b441dd83b709865b2426a56d388020edcb68d657247d59ae1a186130bb6021cb1984252cd6591cb478e6b068a5b24ade566bada2021c196842301b2110c1f0966b07e609faad0c5672b415b461859456ad9f1e841d356cd8d8e0c6a97fc7a10cb5474e8e98f3e8cb34bfc32c56cb821604fab64c6b928ad5ab618f96ad05914fde0f593f6ad8f238432b56c58f42195ab61c41108855b061bf8375198539763ce86c71cb956f620095bd09a9570605595c0ad7f0f4c22a96baac7f4a44b1f9250974b0dfc1ba8ba4ad7b13dc23d56bb8d8a12c2b5cc711031214142744d4185220af2609cd4106ee0e0c6094d4198820dd46a055bd8b2256f2a9dc79b2a763732b5bcb0116c55a4e3c487870bca0a9cb4980a103cd5ad634d8507286d20b641686eaad671674aa7465f8a1a197a8eac79123a92c065808b0306fa2d42b58c6ab061d5abe3ef88caad5b208441956ab839e0ea2580c37707062c02b54c82d289d5a9e27e8c1cad4b07f428f56a38c361542b50c8db0e8d56eeadd802aad3f187c91856758ef659d430a94832519554e3cd86c52aa55a7608b8478ad3722ec39a86e6ad331b1cace54f98ace53e28e4d1c900f15a5e1f08068ad2b0bc434855638cf2558aa03c50b280d56ee3c48787021e56eab49c0a32cfd5a460fb95b4ad1f150c2a48646ad1b1e748b75633876e58cab45c10d027d0c660a38318ad1312e420056878b220faab19c3b92c665a1606c8442ab3b1e74ace568381aa01a28e6c77b06da59fa8e5c0312399089601891cb04495a060fe81f103ee2e1ab3fc5e5054d59f63cf95aeacf703540ab8068acf3357460f837d1a5d59de61184ff1ab159d63559110ac6b073cb1a56338a8258cab35c7890ef61e1c3b9966a8133026c04c81e6ace7011406056718bca0a8ab37c40109960faab36c0a303cd59ae92c825cacd3008c09f5405839a5012b33c1d906e159961ff8668acc705041945569aad22612a26c0d9289959860cf91eaacbf13fc0c491a0a8070eeca3f8ad2a3ff142c8ff9402a9d71b140a494eb0dd959763c881eb02461a6cb22565b808619bab2cc3fb084d595e3559456aa6f0bd4a9b56558d561a4294bc123252d594e9348400a87f086c10c821d287d594618e8835105e22cc3f388f5122605a424786e8ac9f1e040ad964f28b60edc91f8219043a0ca2b27c63f0c861e041dd9613247e0864194564d847a4e6237ac6f52a9d592e0fd844d0a3d59260f78383074620b4b0e56478a7e15143235645828e1b1cafb56438d0a4942a49c36b29260db2b20d5dd17ed58fe0cd82a2ac7b46ec90e83daac7707341d45639828e1d82b1bc6130cd158d60ef80faac67151c32356318ef61dcc3ad52c9a592)) (q (ReplayFast.packedGroup 6 0x4a4419e8bb705c20c145cd823d0d8e1d5c2d3831b0bda5b1c41957ddae724b6240ec32b1039477e1ee9684903b20749138bd2903b0d049ef8bcf103a2ea4bed952d17122f448ef8bbb272e210445981f11225477e5e897db176e54b45c4939d176207c448988af115620c4902833d23be2e6abedd52d0a162e2240ecbb727be2f3c19e8b9b0bee1e4c1a0854f17a22ec42d3823d0c560b2440e8656afb3013cbebc55929f55f56b85917f0cd954b6a9697d386822f42be8d3e9264e2f1aa96d2d317a654b45d497d117760dec37093bf067a2f3c5cd85f72112169cb9c92d9210d5f460c98203256238f48b6465988a2196491254398bee1c4c1418749287248a2a96d52d016a2bc2a96c203277a2f3c9698bd3067a5f3c5cd85a70f2254b4ba557cf86562edabe6c6930eb159b614f80a12cd90b9e33c835105cd5f2e3bd87870ee6467c8fa55238c561e7cba984512a4548b6ba9845124594dc60f69370af935a74a2d57c782d650060fa9400aeef0414bbb57c58ab6089a2e1c5c30cd1458e2af85590ac6458a7f8c5591fe15f0e29e85350b915f06215840caf7f150429c85c8af7b150c29d85c8ae87086cba155ed8ef60db28ccc79d02924664baf46d1909e23dc44a87e503fa5edc3cd95cf02925d7c6e6975928a6155c02886d0a5b7084496d440d881a4ad2a4ec565293a4082873c7952bd93d4633b84609e9f439c7a884851e9d439e248848721cd5eee0cc8118a76f156c13391bb276e5372bdcc50b03e250dabdbd75323ca5b3aa09c50328255ed61cd86430f195ece946866caf6306540dd449f8d06127c35e579d833a5e72bbdc03b2ef55ebe42a916eaf5b1eac3d386bcaf2f13541ee9796887f1044220843f10d95e5ebcb8446af5710441ee9366a83b1044a0e57a98822109abd2c19f0e5611dcbd257a7833e5e96397836caf471cbc9c357a18ad61af2bcdc3b92f355e1e1dc856f2f0d5e7e2e0866caf3b0664015443f83b210fc27c579b88261542bccc44108861e04bcbc1df0985504639184f8a6cf1104221877b28211cae0cf93668e4f1c9c3958550af2b18e443657938aca12043a19020af230364223578faf1a1e32b34c0132cd15e362c586d50aa15e2e02180c0af1317742ef84f0af0f177c2a85785897211cabc1c5290bf121ce43f8872af030aa4a59577f90c6200c15694b2aefb097c6d1577b813e00aabbcc7b507b55dde33e82e8aeeb57349fd84b6a6b7142c1c1935aa89b0824a2657738d4e1abc31e45b987321b4c3c645b18b7216c42a85167a2ce0972bb6c63b232a5db416c519b83e601cc8cd57718036036c12d91948d0f1a2c343878caedf1b543c6868b09853f1e2408fc69fcb12147f2576d81b60a92bb5c58f04b52206440885c8cff1a0433f878caed307e4b54c79d2d520e9abb3c1ed070a06c2232c72708c95d9638885010e8d5d8e0fc838122dd5d5e2e08664a55704c409c92aaad471eac8e354cd83f20dcc8b7530786da0464397872908e54bde06892f6a30f0e0c6f0464f8f4607f41d3884f11ee1b1437688531166147cbab8149260e1b143d181fd071a112c3279557074e213c42587e5112a22ec71395cf28e219ec26d810300a25332368c84f10a6225445995cf2c96533c8c388c48d9f1b4436785508c17182cb5157618c52113c32d575b83f25d6abafc6c50dd95d760fc80732eb74c6c07956afad5e04aabacc073260f514c98392d4aeaf0524362879d074e213c3f2889511ee389ca3884890dd1573e0a495ceaeab4c1cb6757518b6a5d42ba9c79f2e955d462de91fcae9f0f7440b574d8f321144ba588af116223dc47086e70ed61972ba5c1fb08a2147a452c48f234a229428757498bbe1072ba3c5950f19457e23f848b22bd5d169e0802b2556016c16e574384320b7aba0c1f922dd08ae01a822b233b46740924e0b8ade382c310573f87720ed42a385390c42109ab9ed091216a123479e4f1b9e3644f281ad035212a43242488f40ae77123484957398a6614f43105737a17e425c2438f42ab37566c1d35735a12a42f42438f40ae67187c3ae573183da0e149a2572f8bba1882b96c77b0ede199ab95c5b30b7647f2b94c6b90eb95c9e8b59080ae4b1ac43ae57238ef61dbc3354409881238c2096c5c30f5619b2093c12d000a049ab90c5690a7a177430185c897bb0ddc5ee5463814e535ca31802aae3f305c695837d1a9131b65ef8c8306fa31b2b8ec377187d5c6e3cf87951ab95c6628484fb186d5bfe28496fe912713ec449525f852e497a81bc5e5206d58ae2b3962aadb317b4b6c561b8dba586a21dc631087554de3949536ae2f1c8c99747c38b321f0a5bac72b16e91fd610a87f4a71750bc9c556c9ad925732b8ac5f92e27469c1df5711807e478ab87ccb5047a32aab86c2631b4505ce0b981e6adef3e6ca559090adeb306427f8d4cac9f016ca4148a5914a2172a92c0a509de068293ec4fb17f5368e2b38da29ee73adc6284f1ba2be121c7b94f159e2a5bdc78d4f15890a124478a46a58ac600dc24886a4a3a75bd48e9927c8c8f191c84351e38ae608e281ad0351e8e122c79b5035891e123484d4fe99f3642dc13190088c8f3e4c13190028b8f478c2e38647244e01f47f481830f025494a2b4fe983061dec3c387731232520c19894570d6e1aac35c964f09a93ad675a8fe904ce) (q (ReplayFast.packedGroup 6 0x3faa832c2ab05624192a2ac639088150860ca942e886310c44d9535983fa0ddca1044318862065455e819314d60764a528a8b30161e8c52794551546113405f89ff06e64d62a2ac3b7077211243228a2f28aa600aa52d3bf29494dbe9f6936f2775529621881d9016e254c52781fb076a0edc1dc8abf0f3e11442218aa30c52109c2f6928e949f0edc1dc80c90196601240fc0bf2e7d10c6c06898103ee207c2188a6b2bb2494452794cd15165d2c3d194a4ae971c943ac87a7157e5edcc0554a58d261ac456094a5302153361018e3c886360344c0881f03ee6054a178abd076e0ee41c7818d0e36533454587a906825ffc560811b06560c343cd81692ad6293c3ac87e10fca1b1c3bd87c9117a11042188aa2a99b50bc55e818d069e0e3cc06898103ee605401385470f4602fc05b89ff054a254ca2a94cd145e214c45981cb2e96030c97d8abeb02b0edc1dd81470292601ac05c0b712a5207ea178abd158613f4c058a6b103e2b041a08a8b06ee49e240fd80b14d650bc55e8ac309fa60344c081f7122622dc42a881f1516604e1bb944a903f22b446d80bf103d21de0718876903f602c535942f157a2b0c4ff837b103e4efc55f580ba85e2af456184fd301a26040fb980b15160d045608913115e20c4c08916d2561604617082ed2ba6293ac07ce3d06d1602ec058ac2b01b07fc09a81bab01750bc55e84fd0e2202fc0fe83b5077227fc1c09391301317b42135807949e516c55c5805954621dc5175803817e27fac00c18f026206eabffc203037520de0fb91d5106e574aa16d17728595ff60ff8d3caff70ddcb5a44ed8f1a13b4bfb57f98ade5eb2440c88108a55fde3438478afeb0ddca4857f3ae1e313299ac50b03e24cd2bf8c0a508395fbe2ed85dd0f195fb60a39452afd71a0c18757e1afc20ea2585c4511615183630e860d0aa14f7616793dd2abd5eb691f85510bc24622b8ec6832f5959e66178d4f2bba3602b15c5db0bc24c6269fcc4917ae577462a4c11acf258ac60883831a7d58ae1ba971c99b333645995615865e022a644c44d19113f3614a82bc8d5f5854b158fcd0aaa3f2a353c6a70d5e15428dec14902da46f425954df8f52537abf4c2a3053e179c1b657e787d614f420e57e5ae26148a369c6d3065102862f080a0afc7158ca7457e183a20b72befc03707855f6e2ac8585281d5f4e3d3866cafa3027415e57cf856a55dabcac1a501fe04aa5e0c31b17815e3e3b887810cd90a8630a82bc801b0d44006828e8143557c15080a105b95b1e2f082b90c414b0e01b848d2585546e080951aac4311345e455df8292577cae7560582925814ae755f58c725a1aaf8c0d705b954b606c9794a6bf100c366935f096a0f4c26f84490c4622eaa7ac5e1057237daa79c7ab0b824b3aa3dc1fb2be94af630987a7257921ee3628149089e18a4065843910f612d29f7c3910d8e22fa46fc8df0cad4b069608126a78f1b74af8537187ba5e429b4c57704714d8e12d917f00be46229abd4f510014d1e88a849121e54d162848908a627051ca7995d2901f0abc300880f246d37a60c3837d03612f4628293449797032c2279356976f144c9e34b898656096a333c68d05fd119e227970683831e9c2e2866681eb066423384f281df03bc0e080f4911b0e440a387ee892f146c24b888d115924363cb81890a0a4fba32cc6d705e20ca221fc51d27ea13aa18dd7d306362bc4a968b89121a2ea45db8bcf26d22f4c3d4833d1736169c21f93630cb20de42f68bbb0e4a1d5c349974c887f2edc5e7843f06362bc44868ba92a5a2e249b48bd30f5213fc5e697d10e4617b43ad443f86362bc45db8bcf121a2ea4a968b89087e2ec49b88dfb177613fc9f18bcc976f10fc18d8af12a5a2e240f68bb7178e032c078843f2a5a2e2418d8af103da45ec45895f4976f1ebc21f831b15e254b45c4890d175207b43cd95f5116245ec9d38bb1264e465c5e685ed0c2613fcb988bd292ff0994376443f86362bc4a968b89121a2ea40f6839512fe26045db8bd30f222f2c5e787af0a1611345e385150c72465cafd866d0bda181c2d993472e6215445dd8bcd0e521a1c21f4bcb863611445784bb786362bc45db8451179d2ede3d48bb726262f1a5dbc31b089a2bc2486c31b15e224345e987a9176e2f3c30a8bcb089a465c5e34bcbaa5a2e244868bd30f522edc5e78bd10f364ef40ea81d10c2a0c6c57881ed072a25fc4c0851d116245eca3d8bb1257a1674aa98de9179551eea968b8906362bc40f693a69bd3185431d92bd23120a54b9585bb2f1d2ede4868bd30f520cf45cd952d17120c6c57881ed0b4e11445db955317962f446f4974f178d2f4627f8bcd0e4651ea5dbc31b15e22e6c2d395231761243619e8b9b06362bc44868bcf0f5e4ef40e8832b176e2f445d8823d0c2e465cbea8bc7089a40225e8cbcf06362bc4a968b89273a46545dd917726ba499c5e8490d921a54b45c4850b067a2e6c18d8af108a2169c32c874121012f465e3844d257d2436a968b890a161e4418d8af103da146c45788f70dd21b1cbe748338e52588240ec72524610c6e18d80b917510c6e2a7834117a22074140952d17122ec41418bbb27be54545e78bcd0f3218ac18d8bd32fb60e142fb833d287a2e6c48685a72d8d0c6e9ef8bcf0c560d045e88799103a0a043d497090e4a) (ReplayFast.packedGroup 6 0x4ec78b8f569eb3508427e80bf140d3d5ea1087950d263d6c27e8acf130e07dc1db83bb29da5914796cac528b6295278bd4210f2a1a4c01385471e2e0aa41bd838109f2134415197ff032629cc4bb871109fa07dc796851b055e3d56b5088ac9e2f508405f830b076a281c27e8f171ec510d625384349b8b5ee4a1b81f712cd10d63ca83b707720eecc248f571eaa37147ac8f5b0a16608c4b3942f09e207dc0c281d703b21de4386877b098611244da8435135d6126349984930563d0278bd4ab1e2d61263ca83b707720eec395942f09e2075c3bc84c330960df44b389c1309226d2c25c79514f625dc53798498d8a05240fb95f6b08f0e141bd89a6b08b13e44b8583fa5a61342233c62908cd606e1c1890c820b19f408258118e8e5d9e389871114e55cc6c018a2eade343f456d55b184c23b12a08c1ef031206ba9fac7110f2e1d2a982c85525d94bce01c856725e6522a97ec5672b61204627c8a2e820b04141a882eb102248da914c7b9077d4806b7888d2a367064c1b4510b8f2a597a882c0310ac239941144effaef22162564c56704512a7e2b194fa953737642684a978c5618a4557980314792a4e26c94be951f516c5644a4983f61e8c531851f116245ec5244a8394be516c5654a4994c607ec1db83b50b8a100403590fd077229249008ab294c70ed41dc844d21fa2acc524c613084d288e28584fd236526ae1c8839314392536068965e89a325342688a9f076a0ee44fd8a83149202dc4d581f1144529262688a9f129a605c54984ff151d288ec22842680eb3bfc03a912893f70edc1dc9684929b134454f9817152613e454d8a971446253406480270a8e07ec5248dfb01e213fc3e689ab240a02fc91482a313f60a0c9eb8a629537134454f8a8b8c2661024bdc3b907765042268ca8b12f613444d584fd2e612a2e524910512992926228844d152e43f4541497b92f61e5454584f914460e4c52492fd117d2926bb38a9b22161b341988a48a5fb22cc28b51cf83ee578a8b8c37b22e144162688a8f816e26aa545c3b907761c4cc0844d192f6134454d87912ece13e4511839307720eec0f8850b0a3622ac45988bf292e60424bdc4f914460edc1dc86230c62110454144d1a39e1e5454591051526131c54784f914460e4cb2f814909a225ea8e7c4f914460edc1dc80c901a22534b428a82a20b2a2c2638a8f0a161e5427c8a2307260edc1dc83bb0e56298c278942f030e1dec0ec84491506034426891cf12f52a2e28581f10f2a0ee41dd8a8b220a1cac531818706fa146c45687e90cbe0d1c4bd510595162a4c882910b89922a3a882c50b03e21e5498293f50a3543f61db83b928a913e627c80b9303613e42a78a9f307e4bf454b9803150614e42a383b7077227ec31085f721fa4414215910ab07f13e4c1f981b0a9e2a7c4d58385017227ea97ed81b09f260fc2a78a9f1356611c1be838514c64bf44fd5847b07e13e4c0d854f135607c49888281153e0ee41dd94f31536475445588391a3e4e5c549872b14c560aec11982b1389606e27c9227303660fc4d584ff03e26104c018a83308b17b43098a970c52112c9805843810e1002c20c3b50772109ac1fc0b709f14fc60f993f08fa7032c22786290b4e1f4ac1ec32504b560ee1958972b073261c3958976af7f0e145e84b89928a516c4aa47ad8f36145a27cc4f917120cac4a297bf0682257c3d692d3302e24c44ab879b0f5e4ef410381d1125a465411d936513095efe4a2834112be1eb43d78963277e4ef4103893103d2074449691d5232a22bc11d883128c11eb6bdf87ad066a25123d6c95b2f7e1eb41a5892c8f5b051c1a587ad0f3e4ac449689310ec213344a957bfb0720cf4bdf583992be256cc1c85a7067a24e2c1cc95f12b6600c4a8983912a6257c3cc83b50776112cc18851722b644d4457848511ee1baac1cc95b3006254422584cf098a24b44aa81f72aa560c628484fb236724c4a108956971313e45c491b2b05f1e6c3cf8ad6b053131436f4ea79d4e3ad43a28870a2e7279456684fd1d692e2619e80210a822e2405f802722e607641018547256238f43b9916d054a0b628d9c4f9004e0064060982f300660dcc1881ed307260a406591b330766064078583b89fe2b32c1cc02700320304c019837216946ce3d791b2b06f0ed41dc84270c2e60d62268451155960c6c0189af004e006406083b5077260c421358339346516c4da58318bda185c9f489bcb05f0ee41dd942f09e20734c16c76f075160ae27f8ad2b05313fc55458278c524e12c12d35d257d58ee3d4963b24a1608e28584fd13716086285850713655d9e1db83bb0d8e1b14524945b151d13e6c10894d30062a0c1da83b9089a109c0fd83b5077617b430b861313f62a7c3ca9767115a236c27c89ab28422a4c27e87110e8e1a4c8959155090a2a2cc02c13b095113e628584f8aecf4afca3b9804ae63508454944f983f61e5428e88ad0fd20ee41dd83852ece5cc499a818515261c3427c57578f565d5ac10ca9730062a0c4a6879f03f6113c28f981f916260768bd93eca9230df4a48581bb02e2a4a079c1fb01e660668bd88b12ea5605e1dc83bb2a11600e3229802b023298c388872b1525601654994211355600e1db83b901c61122ba5c1d7039e06eaa52c5c1080141961db83b90c7211223afd0650ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac44e818909d247bc457889508fa0eac52d893d065626ac49c80c3038e023c06480cb018e247c50e8a27001e20dc9af888b293d24e60f8850b0f2a146c45b888d135624e249ec39d09f2142c3ca81f10a3622cc49e89d3017225024e9c50b0f2a07c428d88b7076e0eec1c989d3234222340a08149151e488c3b884c306562942526c3b707762934a2d8aa4951f0edc1dd8b8893a70344547493d873a13e449e89d327be2832547c0c3076e0ee405c844312a1296e1ce84f90a9614e42a38541147a583c1c989f101923a9a4f8c1f10a3622dc1db83bb234222340a48a8f14b52516285879503e2146c45687e9230e134427c8189115e1f944a289f12b9626ac50e80c9127346840a4893893e31e5428581f10a3622b43f49187136b0cac26849458f2a146c45787e5136a0cacae5894493a727c41c9862b117e1b143639618936b1e5428d88af0fca0edc1dd92230ee20cac0b488850282051c2618a5092db10d4216850b0f2a07c428d88ad0fd206944e98987031226d44968a77070a02e44b64a778f2a07c48ff49d3876a0ee41dd872b12ee12a41be8187023606ba4dac50b0f2a068c98a838309f213444b889d31bf61ebc4c5442d834a0ed41dd842d300a259a216c1a5076a0eec2169805138110b60fb84350f2a06941da83b707720eec53b87e10fca224445795930a3612a409d89e930461caca1784f126ce269c0eb8779135e525c261842d2b9e26d253bc1a5076a0edc1dd8a7728b660140fb83b5077626d40a48f5782d23a9608d84a8950752043764a7783ee0ed41dd84a9023604ec0b481471345281e3958a7e886b264c56f879b034a0ed41dd84a9023604ec4e28435115a1fa44e28a7703ee009c00c83b707720eec0d684ff3056281ca01942f09e2258c0608a7f03ae07643bc877b071e130c2248acb156660dc06592de94ef06140c4942f15a5281e4e284ff3056500ca178a7f0172061450c8379035510d63cd81f7076a0edc1dc83bb130a564c5699403285e13c453f9367030a075c3bc870d071e2acc21384c32c96112ca7a8acb12c62b6c0a486c52622288c52041a58d26069456f879b086a266c05f80b72e7e258c87e964b1565266e45788f70e8d10d60d28adf13261a4c4e2843509f229044cd88fd0e8d266e3cd81f7076e0ee41dd88b3130a2b4ca1784f126ce06140eb877915664e94261814915951d1e3cd83b707761d1a21ac79b03ee0edc1dd84350e8f1ba46e6870f8d8e2a0a21ac8fd11fe22cc42a898522de500c1ba8a7e834b1a4c23e8795086a281c38781a5300613e43a395dd133627a44d786e911fa22ccb2580b912611d1e1dc83bb13820e0c2858dc50e1a1c442788ace834b10d450387950d260ee41dd874709e260ac0d284d12d024a9c45788ad116e23dc46d885514ee2704567838327e929de9d48a76834b0eec1dc84f108fa1c3c3ca8693034a1ebc752898f130e259c4b8898b0e2226141c9862b115622ec363983a9d4b1ebc3ca854b0a72151c2a08ea52c1e28f456b8dfb1d4f02e44af4ea583ee146c45788f71b9a1ba4363832b12731314528440f876e0eec50e945b14610696349879513a607dc28d88af11ee3d5c3878693081e274c3ca81a524460cf49348ea51d4e24e44e580c907264682753d2691d4a07dc28d88af0fca3a9c4a0807302d93a9e1c981f70a3622bc47b869324d23a948d080c3019203444af89510dd641942d3895a9d4b0ed40b08ef7061652ac75249d392ce3a9c4b847478d261c343b789d3285e60ac6e2874712ce25c41c184d11d4f488c49694451bf625f487e898a8e8f1a4c3868dc50ede1e540fb851b115e22c447b917b1eae0e0c2688747147a0cf4911927b12be032407647478f2a1a4c0fb851b115a236c3a385ed115e23dc37486930d8a1b1c375859d067a488c95492691eb20c2c7534f59876e0eec4ee945b139d3d5e4e08a778dd227a61db83bb0d8a1b1cc1949d38ef61c343bc8795076e0ee41dd818503ae0764261844913a6142c4b389c1133e26d44d781f7072605243628a2293a70edc3bc83bb03ae130c0e6876f0e1a1a4c6e289d309a24a9c1c188af138226d447b8dcc93a700842a0830b06560cf412e9223277a49a48fa8eb513d225a449c8997139607dc8ea8a7706fa274a53bc3b907761cac91791728e1f1a4c53b830b0e1d29de3ca83b707720eec285982312ce2704395942f09e207dc4d3818503ae07643bc870d0ef60e3c22484c3135e26d40a486c51446267c27c94c72bfd288e31893cc8e1f0aa43ca80270a8e0ee41dd8a2309f20a8c20783850ebe611c4b385ed0e5607dc4dc851b0e223d52207c3b507720eec6e2870d0e221c3c2788acf1372261caf7811d21e64404887840f08c1288e0fe92a7116e2154aff4a07886a1a4c08d8795076a0ee4a108a0709fa3d64567898703ee288c1c095ff109e213447b88db084e1ba42f687670e91288e7ac942109fa1e5427c84d1146a5ffc0ec8193016e29cc511837b050650e49b78acd20ca2aa2503c11b0f2a02fc5038a770a3607ec0fb80b7125929dea108795115a22dc46d88551eae07dcaff84d12ffe064cc0885f72ece1d2c1bd93bf14ed3d5ea1089870e221d2c1bd838112ee134478bc1932ffd281ea1087950a9614e42a385412c22281c0fb87110a3622b446d87470bda610221ac47d086a) (ReplayFast.packedGroup 6 0x2dc27c898b254a26f238bc3b70776224c563945b14b21b1c38d84fb071e55a445d89bd1156244c0fd80b712b5196ec178053001e24f455e865b1552600c4fd8a35128a255a32dc65b071e0edc1dd86290896254445d87170e32249c4dc81f1030e4a1c45b902909f2134451a93a301a2261c96f888d1e59249e2258629124e1cccc1f96a5116e215445888e103fa0eac8b793850cba0dcc2cf85a32369254622588ab250e5a94c1f89b89283115caf5493db05e003c49e894113f62544314862b1546289c27d955709f12546c178053001e0edc1dd895112be263e36286c7300d257e1c7956908612546c17893d12822544225871b071e014c27d8517115622ec05b895f13d125b61da83b73085257e28b88ad0fd2489c54d495193f60e3c029800f1546224c52686c72ad202dc4d749418e360e3c029800f076e0ee41dd8953112613ec4aa8a8f0d8e250445d88ab0f5a112cbcc8950928318a431589513006250249ec18d0e360e3c029800f03f61144ba988ab127a1b146f2895e927b24f4029495f917618a43159731154524f6ba988ab127a257c36388bb0c5218ac55298031461257e0fd97b7128a13e4207493daea622dc45581fb076e0eec49e896d11761afc26181410fde0324065895e92db18a4315895f949a600c207493daea622ac0fd86c7117618a4315893d2f6e13e249ec3b707720eecbcc8a268cb70edc1dd86c50d8e3cb2029c00f1582014c56b893d159e13ec5088a3d0cb637ec4af465b942228f44b6898f116223844559205127a2b3c0298ad7152e60bc4fd8aaf0cb64eec52d82af262a02dc4e04a1180a62b5c4c788b710aa284427c4a5b8a9614e42a385410172583a508c1fd2d9d25b60298ad708a225b24c7c00f158224f456784fb00a660bc56b97530a2e25b64af844b13f62aba029c053127b605c56f879507760ee43958a7b076a50844e081f106fa6024a034053a1fa2abc0078ac1076a0ee456784fb15162b7c3ca871100a613e426884270bda185c95b8a11127a243c45992872c96270405b895e927b1e543a6838506f6270453d82030326603a029ca8b15be003c5608acf09f60ed41dc893d14226024029493d801e2b0456784fb254e22b43f48a8b15be02fc4e083831bbd014e3ca8381254e4baca1e400f801e014c545982e80a7014c5c4895f12da592cba9893d155d25b6029898f155e014c4b684f9147a2e244af89451279263e458917b00a625b427c8a3d099e263c5c4895f03e611349d349f18c3e5ca24b6c0531712257c267898f001e605c567854b0a72151c2a0838d1d4e25b452d960f0f463d5c55780cb2c963d4451e920713e227027abc0531712257cc018a3d1ea25d4c49e4f5180a62e244af800f1d4e296c39285470a72152c2a0896d2c1e48bc56b86b922213a9e5c480531d4e2abc4af93b508a224f2753c0531712257c22693b494b70e74029800f14b649d2752c5c72be12e265c4800f244e134433dc7a30cf52e26029800f076e0ee4b428aaf08962a2c56b49f1831213fc4f8496d80a6003c1bf8a5b1381222e9d184d080a7133c029467b9b725a9221bc1f72ad50c7648484d080a71314029854b0a72151c2a0898303ee0c7456383b50772109c2f68437154a13762259826886f0edc1dc98032d0a28c44a28954863b2a2c00741c98ab24b142c192e280a7133c0078b8900a6605c4c38967023a22b43f481f109fe062435c83b507763a940d6411d8f362612029cb89001e605c1da83bb02921ae426e89b903d6014c3f08f5680a7003cc0b8b8909ba26e40f58149105e2244029811d1552600c51a83930f9206140c38a732bb2494452a82e106390476a38873308fa0474c0b844b15162b3208ec79b03d60524ab5953b2aa604747a88557110623a48104053ab9e51c4007981709ba249c5c489b902921b1439983b503921e6c7539593115e22cc3f2888b155210dc45f867b12da521408d811d00a5222ec0189fb111628d2753c0c3076e0ee421784431551137600786b902922e241da83bb03ee3a9c4fd84dd1ead25b6035945289bb07dc3cd81490fc21f9444888af28e2573c4899593130a13744b689af085e1f2a753cb89001e07dc3cd81491d4e046cab58f591262114454589bc9eb307dc3cd814925962612753c6b9076a0eec254499f915e20c4455893112da3a9c3e480cb019226bcc01899e9d4f06140c689a724a2576417095d3134525b61c6839309f2267a029c05303ee0524362847d075625b4a9d95530242155c75395890d453a9e2ab94f711892e260078a5b876a0eec35c980493a724b44fd897c92db0ed41dd879b03ee57dc34984a88e1f0edc1dd86c50e1d25160fd922c927b43f456b49398292389a48fc54b0a72151c2a083b707761b14363898328b625ca21ac50b24f110b63ca976323ca592a0d7c33f09a1003e267800e834b0ee41dd9838811f169cbaf400f92da10d421681a5001e5774268808f035e2b3a445c0c912ad06be285879503e2146c45788f710621f941958a5528c25fb4aa78265067a2782063c37d2535023e285879503e2146c45687e9076a0edc1dc83bb0e5612a4a1784f1023606140eb8779035e130c1be888514dd003e285879503e2146c45b8855001e4bb4268400f83121e540f8800f070a47fa007c39d09f22514090811d0a161c443ca81f10a36)) (q (ReplayFast.packedGroup 6 0x4b6a219c14b00a6140420783bb077206bc53f872b15a613ec4cd87ac8297014c3cd862f081e14040d783b5076e0ee41dd869b0d3a1a5c53f870f0e562b4c27d87ad115e22cc44a8907080a052c52f83910e36121426f9119086622fa38dc3bb0a0245520a5c3bb077229fc3958ad307560edca2d82ed1596115c8a084b521c60f540a587f48d2b12d40e192f08c5f103c280854b0a72003c35e83b5077618bc896915708fe4562317c40f035e014c1dc83bb0d3629fc559872b300627ec87e8ad31482258c56d84fb1bf5103e0d78053001e0ee41dd871714d62b0c3958791157a1c44286862f081e2a8a317c3b90a020ed438d91210e361404029800f15860eec1dc81af14d61cac55e84fd0f5a22ac38887910e2e143445d862f0c5a24941d58695001e14042a585390d7a0ee48a6471b801e014c2808ac307760ee40d78a6b0e562af427e87ad0f2222ac38887170a1a22ec317862d0a9614e435e83b708661c6c8a18053001e24941d586958d321a543fb95388e370ed41db91188a1b0e341c988108a0306bc029800f07720eec280871714d62b0c3958791157a1c4438d8aa3089a14344a989b301724c541c289fe8e37600c2078393145d1436226980a8a031404493854b0a72003c35e81af00a60ed41db83b9103e10ac286869b14fe2acc21390fd08861104b6381d927351436286854b0a72003c35e892907761c6c8ae4929835e003c1dc83bb30566084503471b8a02152c29c800f0d7a11fc38d481f876e0eec40f848b090a451240fc3b70776451c23f91488a1b14344949421124e152c29c800f0d7a014c1db83bb0a0e45248ae842b103e256c22b8aa892bf4b2c489495b956629345528957099625f2280c501124e152c29c800f0d7a0ed41db83b9077650844949139249244cc26c8aa9103f43f440f492980a61a6c286c0b7017e258c531973e8a03249c2a58539001e1af402983b5076e0ee41dd89290a02143434d89c52806140c897911b08ae10ac5659799156514361da83bb227244cc26c89b90a1a500a280c54b0a72003c35e81af00a60ed453f8a730d36140489c49298a9614e400786bd035e014c1da83b707720eec395936714fe299c34d9248924f152c29c800f0d7a0ed41dc83bb1252448c8938481124d255e363962e9253152c29c800f0d7a24a424589269253152c29c800f0d7a0ee41dd915108fe249e1da83b9077644948a7848522a5241e1da83b907764484242914a8edb1b1c37447478326603238dc3b50776432485e84852129196e1db83bb14de516c52245d38ef21d6222cc5c70cd506c6bfa92eb254d06be0d781b100a6116400789b3037e13e4013834f0a8e0a9c268869b0a9614e432d86bd00520ed400c83bb0ba6418c82f84871e620cfc09f45d38362014c22c800f136606fc268869b30421c4c2a585390cb61af41a78029076a00641db83bb067e04fc26a8dc528b60d4417f8f4f21c106be0d8800f0862508402984590a9614e4007865b0d7a0d3c01480270a8e1a6c28381bf035e13e417f82a721d6419c1a89114837f1c4c0fe97fa835f014c22c87910e260e3c00783b70776516c0d78717157a2ae40c6840f154606fc42988bf0c6228bcc0984f8837f22cc44c88490a36145c99581bf085612da207d80313f643f45178953157e5d4c31592e0835f1164029869b076e0eeca2d83110f221c4c0d78ac5031a174c1bd96b50e9607f448384f910724e3420745d3817e280a0d7c45900a6174c38d8377035d1c6e44986c50d361e4438996b50e9607ec0fe890712ae13e4a4b89fb146a18c455445d3801e135222cc95b0cb606c44e2871b00a61c3c0078ac3071e1e6c4af8ad3031a13ec4498acb124e22ac44e88bb267e13a422c8ab330061db222cc4590ba613ec4498acb124e22bc47b892907560ed41db86310c5218bc2198a4115b613e41b98a190e8e185c34e8485236a44724adc65b03622714a10895a92bf196c0d894211389256e32d8ad30362271438d80530e1e003c561838f0f3613ec4498acb124e22ac45b88bb0eda2154a2584f88edb1db45204927922607dc26589928e370ee41dd870d0e36540c56941b18a9614e4007865b0d7a0d3c0298029004e151c0c381b1158614243cd81f10a3622ac45b8855124e256c27c84d1054e257c17f8987252e0cfc4c94987876a0eec1ac8355209e414c242905092bf26d44adc0530cb606c40f8879b001e2b0c284851b116e21543f649278f361c3c1c788bb0eda290427c87ed86ea512a3b6c6310c565bc455941b18346003cc1081f10eda249c0078aa30e2e014c3c881b1145e13e43f680530f22254645b851a8fdb0df4bd741b186fa1c4c0c3838f0c6206c23b6c9270e2e0df402987910e26061c1c7800f300627ec87e8a2f12a62afc0f6862b03631db43f681b0927b2a8c4fd8952924f068c2a58539001e196c35e8029076a00641dd8927027e474a493c00f0a9614e432d86bd00a6249c1da837d0d360eec7af49278e26014c3c8837d0d361d2c48787eb02364a740d7465bb02e196a38cd2d509a11c5e029800f076e0eec4c7465b9516014c00783b707720eecc17865b157e2b3444984fb158e516c52c87170e32145c45788f7124e13e451c86312f322ab2493c6c724f21ba41b986932e66283238cc3b707720eecbcc8aad306a18c44ad8a390996) (q (ReplayFast.packedGroup 6 0xd0451d84e1143e087400f821b002e0df41bd899d13de080c05c93bd127e022c51b97bd00e6169c76183511dbd05964b78147147627242708a1f003e086c00b80b9127e022c03981650fc220bcae983511d7105960f9807302c914e604580731d3514369698a3e8a03272451d8217146e5ef42d38fba89f30cf44e444e1843a086c1b481cd305a0daa268d0251f7e09847784029833e00a209bca3f0a1228ac35c84ff14661c8c3ac8a3f09be287c3d487a7144228dc268813689bf087410d9290826f272451f81fd0f4a28ec3c7821d042e0dd4284968d1456213c35c830f026e0cb44b7843b1435134639187730f4a28ec24a941d144912562d383ba89271e6caa7443b8d8e051c3f2883111ee05a4ae986e9023651b2219c567037910c62c7827724b9103e1b683690bce55da1ddc1fd089618a401043b9aebe363cae743b78de21bec3c643b58a5256121d5c5850ab6098c2d541af8ace15647d041a5801e1ca439685b080eb1eacbcf4029843a086c3978370804f2f8c63d95dd192d00863d0930e801f003c0d2802900ea07dc010867b25aa5edc225884f004e46a40d7431d83ea5d5471341a580d6069203ac00f09a6008400784cd00ea274c225867b063901d601080e703f6251403a9844863b0d0426840758042555cbdb8074835f2a944fd8954829707ec22893ac8043003c1a2802080eb60c44a94021829606bc03a831d004200a62688341001d008601380210a82096c1d592a3005207f496a884f0fca20c41da8a51266225ca1dac54b0a72151c2a093db130659344b843ab801e17041da83b70052594a18ec07514b2052c0d7802700522b1c4c586cd029a514c3f087e5105e213c18f823d1472228427c414b801e134c01080750a82096c0d789e5139e0c74934814a863b0e4400783b71bfa4a8c4eb89cb01a2009c01489dd12d2052436684cd28a607dc4ed87e10fca22443e488af12820614af189e112f627b20d7c06b001e06961da83b72d1d052e00783b5076e52944f240758662003a029c617057900a6269800e804f132400740198f2a146a007c3bb077200a43958027003207dc029879b02be052c00783b700ea26cc4f489b90876244c45787e5106223dc376859d09aa516c4d1814728c25fb44cf826512da265a03ac027001e10c4014814b28920b8439283bb07721cac00c81f700a601d4b1481a514aa214c27d88b312250696014819302965124a66871880eb07dc3cd86c7028e5942014c027003207dc029879b02be052c0d7800f076e0eec53589a70052605c53984fb122622bc3f288f702d2046c26a84ab2e96196c26186c70ee21de4be686e8804f014c3cd8019035e003c0138a6b0ec200a600c81af028e052432d402787760ee43958029004e014c00c838d0f36003c55e981509fe597c93c840f06fe254c05c89fe80530eec1dc872b00a61e6c00c800f09f2009c2868abd302a28bcb2f80c901a224f2013c0530f3600640af800f076a0edc1dd9287115e23dc3b093d5028201ac26a84c30d7e2a0a00cc0190296014c01380290b3a25b44b485a72c6e262a014c00f004e2604029879b003202dc4b39287115e23dc48f86ec804f014c3cd8019029602dcc0b83b5076e0214200859d004e1c5ca9e8432804f052c00c802711160edc1da80850802167426580530f3602dcc0b843b254e22bc47b954f00522944a0295d88053014c362814b302e006405b843b076e0ed404284010b3a1e6ca9e92a71115009e00c814b13f602dc0739817035e014c00783b5076e0eec53589a714e625dc1d58a670f364a1c2658085115e22ac5378401112a2274362859d096249dc94583d708561a7403a40198296605c0d78053004e151c1da83b707720eec00c80bf092606944918a73129225dc1d582a50f3613ec0fd84cb229e45148979061122629bc2ec88af11561b1444a889d096a070c27487150052124409a8f6c834b052c00c80bf004e151c9eb82a309f20e74c0181a50e8e24b44be844d0639069600c8193092606bc27d980d0349124e0d1800f086100660a59817001e006421d8abd09fe26ca21dc4fb0a1226e200cc14b302e014c00c84330f36244c94381fb126110ce029800f157a04744d9440f8186293a1d5c14b302e06bc0078a6b14e625dc22b84cb14dd00a647b888f00a60eac21d4019915e23dc029800f0a9600a429c85470a8200641db83bb081e1e6c2198983123e04fca2d86e9125a07ec007898102961ccc349849309a20d34bdb8a491315124e4b98021076a15041dd839d067a13e412d89692c1225c221dc6e7092a124c2c18559006e4b92219c14b116e21549d18718881f22bc029879b0d8a12ac47b800f09aa1bb41da83b70b3a060c20044078f361ba20a5c14b081e10cc0c5c5072aad052e4da80530a02103c21985070f5a22bc47b81af0296062c522414b80a6140420784330a0e1eb445788f70296062e363961c82970eec1dc872b00a6140420784330a0e1eb445688db02961e6c52a87110e96062c27c83830702268c05f89f48317152c29c800f0d7a052c029879b0866103c28085070f5a22b446d97650e2222ac43c88af111e22cc45b862f00420eac2a083b7077626ac12e8a1d0c6203449e2843b117e101c20286bf0d8a1b043618a510996130c4b9814103ee1fbc270818b09261254819855f006e) (ReplayFast.packedGroup 6 0x1c5c50a87930e320dac386865c8e331c3c0b280b90e2e28543c98371067a27dc389865d826e271c11e862b07260d0419f8a0f12d61b1ca1a946086e304dc387862b067a14ec2a4816527be02e4310821d042e086410d865d005246cc3788a531342273452e89f30a0a0e143c985f720463ef413183708cbb14ec2a4816527be02e4310865d026e1c3c315833d02ca02e41c9821d04324f1c38b89c7142a27dc50087930e260cd450786c5117a23dc04747178a7615240b293df0172188434e470f8a7615240b293df0172188410b821b2da22822378c21d0432086c1b583690ef2575234ec21704365b4232ec21704365b444f94165867a05921b8c8df287905960b283710cba014c10b821906825ef4973465d82ca014c49a89e313d619744e8869d017e265234ec37d0a16061c98b465d88a204dc10e821b236648bc95f899486e3007c00b833f011505961ca8137042e14ec2a4821904360dc431096d1138e285449d8a090f2a03240fd862b08a24e7c95f9477133228141018511032a05940dd940b25cd0dc609b8393043a007c10c821b002e1a7432e89c7142a24ec3788795019207ec0af808b06e21c3c4f9823d028e3abc755835113ee00a48d98a052cbe2662387c54d043a14ec2a482190a864f1c50086ef066a583a377c1490f2a1b14ada94530e864b221b8c137043a085c10c8eb11d360dc411e82630b8227cc50793c72336280234ec21d04361bbc49d89610e1e0e141bd869c8e1f1c5c49a46ef843a086c0fd870f138e27ac377834113ce1c644e880292366277c68f89948e3304dc10b821b0e260a0cb5a8f8713b24de41e490548e1f01cc37887170e1e0cfc4c847178f5e081a387c38506f61c3c19f89648e1f087410d91b3067e25d2378c54d0a7615242a1833f2c211bbe10e821b138e0e141bd89d12366265234ec947236624ba103c01f042e086400b82071f26400c045869784c23b1a029c2170436014a32ec2a9004a005c9df80c08a03169c32e435b86b622ea1b8c21704324b9a0b2c59d2f7a19741a588e512d61f449f84137826e059437786970e361134387895882cb1bc409b8165043a086410d86ef278246b416b89350f02188c3bd895901860764a1f8371067a251c3cf82170436252c0fe850112760dcc8208f9b055a5c1a280c94b03fa251c4a185010722087410c821b21a6415c38b901a8a0302fc34e428989f62a1a0b2c1650de204dc10c821b27820b5c3b981d105120ea44ea4289826e05949e08781287e0a2419e8a46851304dc0b2821b043246b419e8a950f3e085c10c8343068a25e454c93832b2601ac457827f11ee5aca0b2c1fb026e059410c821b0a020a243a5944b17964f0416b87810c46030ca1f871914951d2e2808747843a086c837835120810a261a7839d042e086c38793b506ee14e41448ad88a0304dc280821d0432086c9e091ad05ae1decb338a748e37059410c821b235a2aaa280c1fb02ca087428091e728962f2c5328029154e13fc27e89ad28922ac2280c165042e086c2808a650e3627dc15e85ed27d11c6e10b821b27d20abc1588f8c8e330e4410e821904361e840fc906f2082402438bc35d0e2b0d7c189831525ad1c3e10c821b23591bc609b8219043646b437846fb8d7e0ca2378c13702ca1bbc378869712b2113455546f18432097c10b8fe92f7a0d0409b821b04320b5c06186ef042e1bc44ac8a950f4647dc035975a8de31e7c10b82191fd2167409b821b05ae030c377825f002e47dc03592c70de25d6c09b816512962a043cf81fb068e1f4c54c46f1826e05944a783bb12951a5e09b816508a21a5a373c45112751a764a5894706ea24ba34bc44b129d196e28591e68c5f18bc4db84fb136118be27f8509157516c61bb89f68b5716ac4cc837513ed16ae1b9837f1349152e4fc8a9d06f629822a0c9fd06e6299229cca09152a0dcc53a4501843a086c1b4836b03b21decba144f9889e2a02270c1f908cd06ae1bb974082cb038c3229742826f06ac4f7821704365b440b281ab0a7615242708a370c421ccc842908109f204dc4ce44f9816e114449f4165835627bc0b28a2106e60e0450f84df147d1386270899d042e086c05b8425084624fc840903b1f2641fc83d844d012a176420644e18c2628fc172c50b210906ae10b821b00a606aa171c21704360af42f68bd0847f170490941ab847e5ccc51f8165144202fc4ce838303de08fc10e82172752214c3f5830f023606ac50f802914661414a0841ab82ca28841c181ef030e06aa11fc16514420a2c51f823f07060ddc4ce8221143d08fe11f828b147e1a4c0b28a2109c228cc17282e289c305945108a37051628fc34987a10052287c389850b0e960b96982891085c714149fa4221843a086c8d94165844227bc0b28a3f0517085c10d82898c3e0af20b2c22113de059411fc0bf133905962708a1f0e2608844f78165042e086c05c82bd127e17b47438617146d088eae9946f06c1088627c834104be0cfc4b78165003e085c00b82210a024f7c29c893e8443059410d903b0442088c49084e1143e05941958a1b05160a242a0854705ca0b8c11f4547843a41a22a0c1650a1b0864801416589c2287c10e821706820cfc19e832b12de286c2a08a3f0a1a26741bc89ef02ca046c091830f0d7228aa286c50d0a830cf44e4833f12de)))) (q (q (ReplayFast.packedGroup 6 0xde481d41b3a44e00a20b7c16f005204dc0d989bb0c560c541b989a927460d0419e832b12ca26fc4ca89a1047a051c36396ac83670aa410e821b00524a449ef814d135105be1548025002e03020b2c2a9043a086c0149291029b16ac81d4029829a05bc01482e3036604dc0b2850b13490c5610d903a829b04dc0d9814d02cb0a0c10d8317207505360d9816500522984171816f055214ec2a483150c420e94283871b109e214c5348195112a1f4405b8947043a086421193ed09e613dc53284630ef21dec956844114da077c5a98329029a290a0b7c317210900a610e821b06d2064c01482e302de142c1b8416f843a086c0d9816f05c60dac3868317042e0e842f696d0874307f49c8437189fa26da18ac69d036505be10e821b06d2064c0b289a905c600a454885050de2291c0c2836b0e1a0c5c09b83930432435482c901f062a0b0c3ca816e862f0b8c0d982a902ca087410d8381070a152c8d989a885c706cc0b2821d04362a74171837306fe29f48d989c285c706cc09b821b05c627ac286823d14ba1bc49e48a7c85c7059454e8217065a0d0c1a282e2841b214c3e89375026d06ce0b2821d043608340d98a15062e16c41c183690326266218bc1b3142a083418b854d0a7615242a18371068658421b8c32d03ea0e8c4278345141e1e5c10b843b13e506ce10681b3062d090e10b8f928367085c10d82bd02ca04dc1c9821d065a0d0c1a281b306e21e5c1c18243017e3e0c4b289bf13420dac1b481470d8e108c386877b030a0764511886d13590dc610b8a5d13222b740fa879d04420e9a0d9c21703660b8e52e899115ba07d43ce968d044310ec42741b3842e086c15e85ed0f2e06cc12183a3109e213417188db04421d22171c21d042e086c386871306d625d4521843b14f108860d98221048707e40fa892b016a2592110c1b3044202fc4d042218746213c3f2821d042e1a4c187811b017e25940a38e268367085c10d82bd0bda4bb4429884d0fd6236c285821d042e06cc292874e841b0c5c0b28a9d13f20dc41068a610052088454889a906860d144bc8a9903d61e44171420d82ca2a741068791068a2a62106c165153a083454880bf13520b8c0f5834312f108361068165065a291a106c34502ca2a640b2834312f208340f981eb129602d44d4420d82ca1c5c0a384d702ca2a7409b80c9041a02fc09b83931352061c0e5420d8d8e1e44389821704360af42f68137043a083441a8841121e0c7c3a482430d261a6c34c830f150e04ec4d484230f7a41fa1b8c16513f2059438b8165153a197410b821b057a0874014836b06d208842118a910ef607644d486170a0a21b454a84f921690c5e0b28137003e085c10d801706e210d418b89d513f229841d08f83016a1c6411e8a470e960d447c282612c2a3ae23a5c21d003e085c00b8f912c2a56c238cc21d0432086c7fa835120010e860b2871913a90c5e3b080b9026e0c5c1b881650a9a087429d85490432150c10d8a1513ee16c43cb9003207608f416189f307424f1c429884b14021d2ca4b81f50d8a58441a3960e8ec30c5c21a837102ca1fbc50a89f7127616c43cb81f90ec25d023f7c1650cba1c6610b821b057a08648018f932076191c13085d9012a3b1c21283f7210241ecbe0907c862f0dc409b8393043a086410d89eb138e274438c8797017224d4801903b20d203240fc81ab05860d74429884b0396525c0a083170d7e0ca44e647bd87621c4c1b093970e9219e42ec87bd297d1f4e0fe81f712f11eb605b80b9133116c62d889f8886b0dc40b2843513f228544e389f70f2e0ddc0fe944b0ec3214c425874b826e0e4c10e82190436400c81d9069047a0b0c160835d13e6525c0e5870f8d7e598a21ac3710e1e10d238dca7d09fa29c238cc9eb06ee2742387c1650cbb02fc7c14435886a059432e80bf1351197621a865d017e270a32ec43506e21e5c1d08853109a1f4446d865d017e04dc4d284fd0a0e26dc4d880b9125e03246e593ed08a226b44dd84110792185c213465d8f2e10d41b882170436197471f874c8cbb1c4c275c0bf134910d61b8816503463e0c275865d030e10d4530465d82ca0dc40d18f8314ee13aa292c11b28d513ae0b2837103463e0c50a908502ca2a740f789eb0a1a13fc5688525156213ac22680b912c1149610b84111f6609841318ee507fe440a275c137278a21f442a839e86e3059410e821b00520dac1b4870d030a064c1b88a9d15a2270c292865d09fe13aa32ecdb5114514961b889eb0de229741a78137047a087410b8219043614948014371843a086c1b48193030a1bc41a78165026e085c10c83710cba1c3c11e871913521c6c292cf771fea400491b85d9012a149440991851e3a20a43fc830d000e404a38dc029136e13f4450889f2655001e00388b48e3304dc0b2821d04360da40c983710cba1bc4387823d00520e0c54885050432403238bc0b91295090633e886704811c3e5238383134119764ea838313290dc60b281370e1e0dc411e865d138d1c3e10e821b06d2064c3788029148e294c48689a08cbb087410d8369032600a44ea89df132a1e5c0f782e286e305941a78029043a086c1b4819304323fe40c2813706e226a44db87970742214c4258849240a4bdc27e881526550dc610c850b203d059610e821b02ca02e419e870f06e2) (q (ReplayFast.packedGroup 6 0x16c63d386150b6219aa473c3950f5e1a1a472c6790aba1d042e886a311d24614412800c91bf09ec02448bd8ace00e470f48a18ac6122c39f87b9078d227e3918754911f1e74b00488b8f425d6a43ec1fb01e1208614188211b0d219e2b4862090930194734483f8b7a16d4231481f833e1cbcb134813833e1cbca3f847706d920463d4960c8fdf029c2f482a280a758a4176815100a51fae179802a8fa708ec92c858f08110ab68268fa7055a43623e6c0e100551ef60ca980c8ec30dfc8f3475f9932112c643474fa83e15023a5c60b0532536c2314749ab6e49423a3c45103f64ba22d7c10308c116b638884fd117622ac00c45218b5e14842d645918b225d1a393c19501764e2a007c00f28c51c6e00797ac8e33003cbfc46a7801e1a9a306c00f0c19182e007860a8e2f003ca184715801e5dea387c00f0e4d1c36007978c8df7003cbce46f1801e5eca373c00f2e8902c600780b08323003c0c846d3801e5d42367c00f0d9d1ad600792aa8d3b003cbb94699801e5caa32fc00f2b7519760078f7c8cab003c7f0463d801e5702318c00f107d16c600796748b57003c31e4551801e39e2149c00f05251536007947c8a97003c8ee4547801e48fa2a1c00f16dd150600786b48a73003c9f04525801e4b72286c00f251913e600788f289d7003c90f4467801e47f20a8c00f02a1053e007814e82ab003c0aa402b801e00aa231c00f0aa110d639f8522881b098c7fa423f8f5608fa1d1d3c709a90e863bd866c86e3087410c86d2851307c4144435f83f20e9a0d5c79703550d7623f92f286b71e24be54357813a473219cc03915910c5e3d196a4862b38ec6e943138ace3fc2171c7af238d0b160fc96ce85871e8cb8d42a18722565a144c795280d0a1e0f5865e850b18a432a42438d065162103c2671fdd06ce0f591d482df0384b4b4165aafa57e20a6d2f92b55014e3bc832880535bac7cd40258abe17e200bc1370436005c0a693c902ca053400b8025005204dc1c9821d043202fc30982c327a60634029893b019207ec0b789fd0c6211349f693d90f9a05049028839065224048ed831313e505be0b2938f00510596029802500524b4c10b821b02ca005c2a3816f029a04dc1c9821d0432086c49d8a0913f2032431581f90f424c7481d900310960d741af87c90e2a22ec0a086fb13e505be0a68017026e086c9e4414d802e087410d8029252204dc10b8053128e05bc4fb81b314ea053453082432da240ec0fc85ed084a108c143828508ce41ec206907e8367087410d8029252206ca029c0b70049005e01280b7002d008606c886c802f008410382a1002e0a241b982c5031a014c0fc813701920e4c10e8219138e0d0c1a2896b141e1e741d388530396051c0a489f3278e2802162c20705120dcc01082c380521e9c01280bf0c2647cc5024289829a00a401087a705122a4430991f285130534010805313f200a410b821b0c261d743af86b90511005e0a68207026e0b1400b82c3148d005e10e8219278e0cbc162814d151a097c09b82a10192081c1c9801f002e25e404581f300e60524a11821d04360d5c1a98eba858b0b143a38206858b0a84226802900421e9c012821d04364a4405f8613232e1502161c23d0e310a860a682070052008410b821b12960dcc150893a841b08f47564207843a086c0149291004206ce10b81b313ee184cb6841b3804a068c10e821b00524a442754021804a00a49698020829b00a4969802482971e7c0a54021804206cc54a814d058627520d9c025005206cc1038343068a26343b1895d15aa07cc10696ce840f06cc010821d043600a494882c313a2279c1b986b12e66271a0d9c021043a086c0149291040e0b0c4f181b313a10b0e00f82170432005c9738183011506ce01283730366169c05f89c6840f1e7410b8343040e0b0c49581f52d9e213c21d832d12850b0e103822183f25eda0a6c34506861f4c10e821b00524a4410b8a61129625e454c814d08a20a2c1108a468517564c21d88ae8443114409b80c90c560e4c10e8219278e0ce4546975315324b7c362835b1155081e1a1898903fa1e8c10b8345065a4b5456a822114ad06ce10e821b20ea0d4482340218e16167409b821704365ef41a187d30366081c010821d043600a494897330a7106ce2ce82070d265ef41a187d30b3a06ca010c62b11ce00842f69165057a1b9a0d9c82d0365081e09b894b2a462a520d9c13712ba548c56a4165857a187c014414d8f461e6c3cf8a9506822b52012c0250052187cb7d8025829a087410d8029252204dc10c802513ee26640c381f10516151c801835f05860b040b289f3036627e43d492270666081c4e34165826e0b041618393047a1c544e387a302c90a2e4cc81f1043a086c014929113ee061c09b8393042e16ac1a8835913f24e8c1a0896b141e1e6c19589f30d8e10ec98982c5117906ce09b8393043a08643d1944b10a6212c0e5870f117500960a6821d043600a49488137050626941428287004a005c0d9837f14c2489c06041b38436085cb68821d00524a441218423084a184c83f907b14ea4204225840c82cb0cf44fc414d8052009400b814d244e05bc060414d82ca087410d8029252205bc0a689f882df0a2c0144165843a086c014929102de06cc0b28a6083670aa40128017036603020b7c21b02de) (ReplayFast.packedGroup 6 0x244a2bcc5870fed145633b88bc8a272f045e98377177514460fb86c52a7d12661308da288bf1fec3db94ce883714dc2e4440980624ee21d9c0311b4d0906419846283bb4a0c194403d807a38b20eac6070cd5072613a950a8253008c1524055856252ca01ec129007a0c2c02a849b0392256202ac1d50252133402a823b007a102413a856b2506126c3be878b0eea1f4c1e4821908fa00d4356830511e6118c6b584270b96106ca9881dd078225540d48e492efe381a0eec77d03ba0db472b8e391c86396470489530ac207961a8824083ab07246e1403d825200f41e485130a2a015493881d508010786a9a841c83ab072409494752a5613341e4805504ea163c2ce821903aa109c96c926f11e619c46ea8e371b8608ec70c8565025211f48d296df10b2217c41288d91c1e36cc35194e90e7a464a0eac7870eea144428a809f083a108c33597c2839300f409484cd079201543c387750a221454253849d0392075413a866b084e5f0cab741d580aa04a41e4803d0a261454ae441c98a261454938840104321df43c182750b1e4b6449488f2807b015411d83ff081204a41e481c9095209cc2678579007a016c10c80ab1281072602a823b07fe38c46f9840900b609cc09484cf079208643c381e50a221454a95849d1b8600ec04580ab017200ac07e81c9084e54c420e91890a7a4ce20e4c3af08be04a41e4847d24de108c4888dd5041e38dc70c8e0f1c42469433c8859039237742ec8e04831b13f45f2405580aa12647188129079207840c6830d060a370c1d98263093607521d9c12908fa376c6eb882b0ab20efc01b951a851b00dc96041d582520f2423e89591ad6156c9bb8d610352390a02ac3ff07e60784094849b094e0f240c6847d03aa077418281bb12b2083c4ad8dc71be2395c7218e391c9a369472a80351ad60ecc0d4867d00aa550c130812b1ca21f54a988805104a1ecc704950d051a0baa4adc12908fa4ad401c937910c61f7c4ad895d1ad653c24aecdef04c236824adcdbf04c2364a4acc129079211f46de8ddb1bc620ac0818955806e551a4a9c2a905620aac72c955f1c11253e385817d0699252e2b29376928f0c0c1944943893a24a6181869083c3078449483ff031a37ac6ea8d9f04c204a423e8e931baa4ddc70c48878aca221a4a0c133005524d615882270ffe1ff446c88d112631a8c29691829253063424c81e11c622444094847d1baa38641319376831b063413d82790616078494a812909521e1c0f2877503aa03ec3368935125224c249ac5130a2214542139571013e151423d801d2fce1002498c0430a2607540ee85110ae60aec31081bb0a8a0304011847a83c30f24094418d8f0607841808329031a04a439bc4cd099e0d320c6c77503aa0ea2094c931061624c439b8129081208ec718894f04fe0632317c5b708c504a6094818d12621c04289834309a904a6498894312821e1c0f281e103ba1e0c094823b0c5e187c304830524a20ca41858df705be5c3c70a8dd505563812317c9410efa1dd43ad412987fe04a46cc825f126215ac4a0877d0eea251c9e592828253097c498870112821df43ba875b0c260c343c592d90fa636fc12f802f129624c42b58701060a24d4317894312821df43ba81290fb61d6c42f861307824a0c6f8494b92621c042899506831b250c0c685111295253e11d957b04ca365a4a5cbe309fe3242317c93107da1e1c1fc8783081208ec2cd8575128214440c6862f0efa1dd43ad860912931aac231494792621ac44a049438efa25043ba875b031a252c498951f1286251c72b841f1cce39c421583ed1cc1251e498951f128612349308dc89287120cab9893192821df43ba85130a2214543aa89472e92107c0118475128624c4741847f1cb524c62408930928306344a489412a65252627d85110a12141c61d4947831a250c4a38949129e252e4a5850312a5252673684811291254e28885150a12309a4a7c42b129e120423f8e6307da396a4a4ce672a4225224a7c94f09162524a908e6107da395a4a7ce831c3a398a4a5c5110a2a13ec6134947928e39c4a908e7d1293123c6e14947890239f24a1c18d0efa1dd44a087592a6525060c685110a1630b249fc44d1a8524f606586290bee4a3a49dc03526fd24d6289851101fa11d46b549318916395a492c6132ead063628880bf124a06344968ce509fa337a496c50709f633ba0c6c925125a02dc2888515031a141c27d8d6d125607ec06589310eca147a498c79b0f46362c1a08d58831b07740ea81bb124a24b46b98e47016e24c427e8b710a2a35a406581fb03191d96458917b10f906360ee980d17a605240ea81bb02361df471e892106da1d9469d818d283124c63be81dd0a2235f41bd8d3706060db2496c925016e24b2497c3f9084d24b628a892d09f613f46b4844d16e124b6288851512561134aba492b96d6141c5bb492583aa077449281ba92531df43ba960c924f04ecbff49258efa1dd408d95730eb1248e453850e9243052421b491f8d22118a488c5570ab6379a487c4790d061c7c3ac490d83ea5254b4c814704761674af395a8920f2ee45c28377170d24062a387168d9b1b34af548f38c0e184423146b38c3e5c92354c5110b8e1ac43d287230eaa1e340bfc6090c321b3a0b9c0130036028c045817f02e5185635986a908c5))) (q (ReplayFast.packedGroup 6 0x13a605182a50546065c31d86e68483262c04394052692181c2e283a109d20dbc12092b7049a4a8a274c087280a4d2421185c5074213dc212840107a6184c05b898b27be1564543834306160c24b40903513ae1314a3a8455151a307460d8c2309fa13a2546c37307023052545c90717192a1e1bf838506f234ca541d099055e40f2540ce03055e38ca2acc98b01ce19242e2808726921094763908704be41ec0198559136a09b4801498b8b8a39fc2e286691316021c2e2840104fe2a0498889b69503021c2e2840104fe49c425c84c507425014540866927be53d495b836d2a224af4181830523a6275a540c5c51cfe41ecbbe8f9294ff3e4c8438ec720fa156c018924a94fb3e4c8018ec72b4241ea4ddcf932006421c79a893b8b0a24ea218cf93137641ea12ec43104b929ee70182ab1ba529e633f868d061d29de7cd82ab208129d67c9937720f529ce302860f08ce18fa22cc7a708b129c63d385c70cd929be01b8f0e94db1584b194a6b9f364ddc8484a69828e52eca304a6783be17fc16e4a65854a5db42c797708bc711ac2f14a2f8cfe28ba234c4690d211cb63968729107d298e2b48a5494c324448fa4a5f80fa4d5252ec56d2411296e3cc86ec94b3158c2b396d91fe500a6abb8028946f4d4c01547879b12142c27e8c36872f0e5c3be8787146d294e3bc8a5294af142cb534a5592ca1882058c0a90161294e2f58a1c94a352d425445498e5e568a29dc5490a761882527c6872499293620a886c9483109452043a18ede0e82525c40107921352524c97704a92916522827e948f1b1cb244a45a98a10024a9d4c303a2254a521d5d108e5254eb03853d12a508ae2ad822a8c7f28743be4173873618fc16981730549278600d89e09483100426496868b731e942dc4a3f8a16221214fc567053d28f6105834d0646079a51dc119005528e62ee8a378e52118a4f0c01113c128d65db86d908c528ce5838b592bba2dc2237c46908de1352495c92b09f613f45b84a3183ee2bb2517c687095128ae0a68400944f04643184a25ad121352510d273084d287e40b84ae943b1b6c36b846294371c3c50cc6fb09ed284625f9270938b0afc09b82cf0536271216cc0a105b1283e2f084628df31be4384877c941b5f3c29a9208941318fc2a395370549281e2e3962c940b074c0f180fa9407307c1bc8d2e80ef00bc03b4a01a55e04aa4ffd583118d27f63ac87790b36119a4fdc4c1080127de1b7872d048127d604e97e893e7005c3d386990ead27be2b9954893db165cc1e49eb899205324f4c96508c5279635889e38f4a1d5a120c017046609024f0c01d0dcd277e2af888111d927760ec882b83a206ea38dc01701ae20ac38d49db898a50ca4ecc7430a1d275e4eb838106fe30ca415c63b2622501441594f493af354c1c28c1893ab108c22294052c6a02ac059840100ce49c401584b905e604624e4c2752505259e04e89c9282910c631d8e8100761b9c1cd801729ea259c0cb8151021e10c41b6876f0cd9274e04e85e9248651fc20e49d1a9520dfc1c08bea939f20cc47949cd833e47ac40949cb890e4de24e4c09d0fa606e4031854a85fb0bf423149c78166109429c9177080127160a7896093871d4c33f4543802e150a4e0c67f08c526fe73f89b7080126f62ac940e9377156c2d4937311910be62b480170b661ebc33082f893730c84a6249b7865a53124dac04f0b0a460214fc48d26ed097601d805b2aee027429e825d053d150e2a1836e85f320ac231425d802e00ac12e819705f2103a4d9c19103cd26c6085802a935f48242b695f289631cfc3a2908a838722bc4558895113a12c42598767038513a63888019115e22ac44a889d0966070e0e184e8935b244c9fd96ba9357015caf249a9872e0bcc04c802a934f055426144f58df613d24d2c01d08f513ae36785c709d5268e38784f093431dc43c0866a933f1dfc27b499d8aca4eaa4cdc8d110d1265e055802a8e0b1b1c38241d58c6a07524cad1eb0839203e2e8880e93271c3c27b49918aba1cfc9008434834b0e5c0d2877c88331064279498f823215320cdc19b131b065c015415382a604624c5c4232a591c1611e870493130dcc9da49879b72564a4c1d5152d39260610280d703cd25f614d819b273646224bbc06300be079a174c491006a48ac42f88d910b22094080867912ee221ca5b82e892f7099c9bc497980b201f402b87d292ef159c7924975807e4da242bc49110ae3c2491549738e4a1d624b8c0e324cd25be389837d2f7125b67d290cd04ce3b624b5c2d12cfd239e2b08226807b00f44734849807a21224b4c03d2811164601e859082e700f40b943b7807a0eda4b3c03d27b9259601e97ee89db00f42764963807a5fda4b0c03d2ff905d601e817492bb00f4b364667807a199a4adc03d2f69256601e976e813300f404c4687807a1a1a33fc03d0cfd254e01e9166923b00f4b9045b9807a16e248cc03d1c89244601e919e8d1b00f434648bd807a34f22a5c03d0a95044601e81108a4b00f4292482b807a4f0a16ac03d05a91f4e01e891c8e4300f4390478d807a49623c5c03d1231180e01e860289d700f42754787807a47623c1c03d23151df601e878c83cf00f40f34775888a35ba364c03d04321d443a9860924b2118a22dc45b0d9212d213bc05b04ee4cca39ec1492702) (q (ReplayFast.packedGroup 6 0x208c10c9483016e1f0c008801b003a26bc29c859d0cc20fe4afd850d05e20974262945b027e5faa12ec77b0c7658941b786390c6e0972411c6370c6a1e0419489cd0cb2087497387ad8b76118a17dc0d10656034412082fb0f5a18f217dc0810c76097cb27878101a21964194821d2bf61432040c0d1065602041fc88232e460344040892d0b6616eca0289c726220bec21349c7904603440ac8081125a097c4d780ab016609043d689f90b6616ec05b94050b3a1f0c9998dfd003a097c3e1866b138e2ac412ec25d084d271e262945b027e5c74b23425d89aa11f44ca841710260974a2e8cc719a90976aab825c932b2654231482381a20564040892d04be26bc12087ad13f216cc2dd80b7280a16741cc864901ce198c4798423084a1b5c33f868707e6264c1cb945b29ea1354b23847d0236285441189c714f9285612e89c7104527e62d980b3015658d432c83f32cf623cc01589a105de0ca23d6c9f9142a57743d642fba4860bec93949c7a4aa2aec8cc8ac29027204c7c9492d87fe0202166d26f0cd1020604082cd0a7339fc20042cd84be0204334926f25ce0344190940507421f0c9888e8106da557a040c669059a09049c9801704be5c44bc7806b02b203441cc864901ce01f4040892d04a2166407c80f708464adc05b863d084a02ac0f3802b0df60454a2d84d508fa5a0451b853910472ae4409d4ab20f514e64098ba719aa1bbc66644e9a4f20fda166c017074219a4068825f01020b3499c93112c5613a429c94f4859b020403e978f01a203e407b80ab155d056619880d1a7be29942e087ab0cda097c0d292a3068218e41208623138e2e9c6548cb1199213340fb823d01a2171c66582cd19aa208caf140b182b202c24e3c25f073a0d3453f89c6959b184c22c4a7f8b8229c24e3c39d138e299612f834c8f1b49e43c68a7f0a1633d20d2c7ab04325f54988863b2d4658ac9679179034a29924e3c0b704820e74a7984cd099210c412f87ab2faa1b8412f87030e1619a43239711138d2b2e1be8cbc95932ffc1c18cf4958f0dd4725443183fa1e8caab92d523ca10c2562c7230ef92b0e5fc838319d12b06098813900552afe3ce879719e92aee5d28b809027204c55d4abd82924daa409d2d5109e1f94aab87a32f8e204ca294abb975a0e0c5c04813829206a45fc44318862204c78392872bc6300254dce9b297a3b8a53fc1ef2b3a5a6465b4a7d94ae335251bccd319da2ffcc0d8cf4938f21c4024830906022a6a2fec55f2e2617f2496c3f50b351e365ff969917dd1c6ea3f84770a91150e11d82570a2300043c6446ba78e1f0ca2d4431a8ba24b467243f799a62e9c66a93eb199509766668cd30a222e9a120c2a9048226bc12e43ef8aae220213bcd2d06f2306212ec46b0c2611ac218825d280a198c2b493df0b661c6c95b854314fe11ac218856904ba198c2d9871b256e090432480e72076420455d8ec71f260fbc3e18a7d04c2400a12ec43104ba4c4413b846b00764f7c00b807d0b660fdc21189a9016e02ac4798a3706f526a681d9081200641f404a907e886310c4235824105520e84a0289a90bc24adc6fb809d2546271c1b649a9886250141d093df0482192407393112dca0dbc4d48a7f816e0dea4d4cf931d8e29fc2ad80310f86220480144318862097607c846b05524adc12e92a2886310c403e83a101f200ec9ef80b7002e0dec1b7836b03ae26a2218d6e5262211ac120864901ce40ec84084310f862aee211907d08a641fa218cf930ab6420423586492006191c2c285a911861ed4218907d0846558483f44318c920fc4218453986da0a6c29c4ab99f0e3ed47d884531f65286e1f183e51435267e37d84f283b7076c4cf4ab3a8d22f8a558c2ed081d1bce17683688c2b1bcc30a4aaf8732054401581e702260ca2556d00d216a41148558095213d2aae3ca92ee955313fcaee8d7c954f3c7480296df202518564b28614954b14242838bea8db31b642cd46cf862648a20d2c6cf034910ce84a8ed31f3e10cc8064aa3836a3e5254ed2191d9111ae235866895372a6c54e826520323c7c80a94e120492a7687a911721ae53847ae4a9b9de23b8c74694e11db51a9e00b86a70ead277e27d8c3a939b0c0419449b5a66e3dda439c55b006221ca0a7c151029e0d32440c265136921fe299853f0d7921ce133924a814b029437d841c88d717041f9846a88a710ac229887329a111ae44090a31bfa0fe444082a9048229747d190b90b7616cc32480e721324ad442d887f08a610ac85789df2622490c93989d3095e11ac4e649df8552090452e87ef2da122061f98a9b07f20aa46fe85bb0b66277c1548881048229747cd864901ce2a741ff8e989103220454dc24105522974b68488187f222024c0c981259922061548dfd0b7616cc44089df8fde274c257924324e6035cb30846b267a1352440c0e70c920ac454d83ff110241f483f89df20f522067668ecb11023b2254cc0b315312a767ca8f9713be3e6254dc2a9048229745434a998156053c31e834c812b176404a4a8d8abe122c39f9714812b0254215929f2ac12206215888125692a1e7cd9081056242e21bdca87151a302c1bd8c2293bf10ac4ef4a978bce1df254ac3670df12a4618093c6951f5b5484c4a7f9f26421c763826714fd262e7c9908704ce3b1a2acc2ed0651) (ReplayFast.packedGroup 6 0x7dc964495ba1223e6c85d95ad1e790b564ad959105a92bbe57a844b15dd33162218441102e07440ef9692876f179c2f283b69847308c5984cbd88a22d920b9c08b00b62784963817305da1b9a65bc53d2c564ce2644c7a50eb118fe1cc863e990f48748e84c7791ca40f2445ccab19962cc467080c9111531c6a16881698db44a4240912c988f433484388e5208d223eb82888e98770d94a7e82fe8677179c19d82a4986f3cf424790ba985b432c7a28fa312764042614d5571995309eb208ce4984711446704bdd97ba535a60ec6c7028e5a4260dc0130116015c90b4c158f021dec34885aa9817422c79a849120f52f96589845118a12f76bd384ae97933e8ca5e90989773555c6684b2b88a22caa447ccd119e22eac4478ce6976f2b345b346e794be004c04586e70f02565220dc53f08352eb60ec9188974b2d9c56683ff14e12e366388c7b06ee325a5c4cc7b192e0e0c5f14b8780560bdc3064b85a0f6422c79a94e120d10a5e10d8117296a0a5c0154b77981e30cc1bb8c1896df1f1c228955716b1185637e8614966b14dc3104b1d93a234fa53fca7f212d29ae56c8a6a95bf313462a8b8f18a63114b2e8bd695bb425c83a90cd10ae3d0a56dcc29089a2c32111cc63192e2f8c1118c7095b32c74644845116392b5e2d5844695ab151c16e4ad39f3652f48484ad1966a3fa46294acf8f524f92566ccd90b4e3ada149d44305252b0e176836d0ef2156255fcf931b4641ea55dcf93297a41ea55cd09120de42ec42b8f3c95631e5ca5e908d211e40148488095207929fe80282631f2929f657a8bd5179210b45e14a75861e29ce23b91d294e3425ca5e8fa085b7526c02d949901ae0b6a532d0a1201e42dc82380952159297e00a92628c8f191c53a4a519662113466b4a0da06a5fcc5534967a986259a4bcc01b12f11b2630c86c88813099c2044719802e1c624a9c2cf12a5281e0408a0690af00dc42b476d8f3a1db238bd3c10e2d18c6394863093df0ad4b2d497d83e2475a20cc2b514190ade15b89ee833b067420c40db81b625f24b9c7a912e529063cd928691e7005c4794a37810601fc00b802a8c1f183c3028a35802e118a288c23b0a21165e2cb877c94470e4c5114a15832e4c1a4fcc7992605273e0fb91bc923b176c48e4655802e19524e3c49b297126fe22287c2829f185cb32403f802e0d3450e834d0026005c01f926d029e2732009c013248d26be5648cd293032b0c66640e581ca079a4a6c09d29ca00ac17ec19705f917f62e885fc895b00dc256492d820241da411d4b50532584a3d5cfc31ef63f047e280951f111e5e7cb8f991eee3e6c04a8f848f1b425484d90991322424a378c8e30c6a14349de82bd039a20cca7242fb8d0a0bea17ec01705fa0dba34bc11303cd18c617a836a8a7314e4636838306ea31da29ccbeb17ba2f7a27bc2f306d10bf614c82fd06d91166528830e86770d9c1874337a9ae20cc93942cda98a09fa120ced3201a09847cf42018222258a097c7951eaa1472040c0b90101034651a877c81030344040812f04e609d419b92b901ae0902097c0d1010204bc2c782cc825f03440408085059a166429c4081a7be02049be80d1010208645388201025d02060688219010209cc9a4940506764c4412689cf29e90cee068827504e626fa120d4c50a710206040824118920204120833b18a9034656680d1067e1164068808104820cbc1a18c4518aa02041208c53189203440fe9599099e313222cc4d301a32b3406842018732171c3d385b314e61162097c5c106990346120808101a20cb419580b71a7d034606885c5025d06c667a8377198904be2e0812e81a358dc06880b701020904195832d1a7d0346b1b80d12546020412094050cd20e8495b85ed0c6207a4104820106de1a5c1a284232a5a13dc2ff86f1071a2afc0d88caf1976300466d8cef028e2532378ccd517e632f4144c37d05111a5e62a8c4917ae311c3cb94668c6319a495180d1256e28141d09635280a03ec04c80c301aa1a5c13f834506020cf4318830906de04643348573042e108c1d09405048202dc29c84f7097219a42f6846f0de21e3c2ff93ff0f1a32c466a8bf3199e0e44885478d871a06c4600965f19dd06c6a2e95dd03622fc234bc0fb01aa4d0c334812f0f56290433645ff974e2eb4aee8b8081a319a430980d1010e02041208c55010209041958c490677090404095dd016e2f5a068c08701a105667d68fdd1faa3e340828fb481a304bc1208081171e31140a3806b01a104be9ef834c81a319a41208081099a07dc62694530fca22bcaf1861318a902060ac80d10102097c097858f0bfe08ec0008205280a2602166c2052b7a4cf212ec7a70eb504be040832f025d069680d8fb504c23b9a0b2cf930d2e400a097c15904be297412e92a301020cfc06883152c6a02041028099280a297c0b281590b3a06941208459016602dc097866b0f1e133c26582cd03fa10c43c6412f802e00ac286812f05ee0c3c17dc68302310b366588ca919a61c14666425d82b216cc04080d12572035418a9635040a026433186610ad202cc303801708c600ac0978a7882b3034404092bb02b2097c3e180d10a71069612f825d01020cec0d2425d8b820566068825f059a4b9a068c08501032b34068832b010218ec17d9635280a09040ac80d104be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e01d805b011602e40478008854b4944b63408f8076016c04587030e120cc4a4c82db25421e2c047809d067500261fd800884d35f2426a41e996f611346b8408f81ee03e41cd854b0b0d0026047800901ee03e403e803b002e09a41a6839503d109a60478017001203dc07c807d00760e640f4c783132d023e00480b9011d04468658c4720e9023e004808f0a9e0caca4c9227072a03dc07c807d0076005c1d487710ede09a40f4830b015600ac088947509aa05541fa84c283d3005c07b80f9010200ec05580b70056043c187869303d227d40cb94a283d35b440f4836b17922b4c3298bfd198625bc6794269802e03dc07c807d007649bc95b80ab084600ac088810f07ea0d72087c10f0d2d07a6b6b8a70811f002405c808e82875b045019704811f002403e80b701ee03e4040803b00d60d341cc801701562a6401581e7022206640cb814303d2023c55792170f0209a4904853507ea0b9a134d6d10819023e1a68399001203e407b803b00fa005c04080b7015600ac08881e91532050c0f381970332039c035823b0bae087c90485330a6a4ce415294272632053420e85c708a64954608837b130214e43cc8269101a23ec0474453a10241f481d907f22d6114a2ebc00900fa0d341cc80f901ee00ec00b8081016e02ac015811103d22a640a181e7032e01ac2068553a7f25b42206ca7117922b4c329888e83d30fd4a2d41438076005c055802b05de03dc1cc80f903ce065c088926f084653d4187856f140e00848c48143278e51e41f5835c828715bc0408cb72672188429f86c8801300240a1803b01160e544bc81e924ca11f4253849d06120aa45388ad3007e2f24329878d297a3e7c7d289911f390d5e56c8ad28287050c1ab82b505520c04937830b0076022c02e804b029e02fc81a8173213641ac84c8c7720f505ce81a9163077e216442e87b5104a2344206855302e63d0c7a08f3d0bae3d1a0b9c71d0c8e05cc56e46478c8e538c373471d957206a485a46e78ca636ac56d81a92089191e84e90a5213e175e32984348aa73d1483b90cf20920404a56440da10245ac8448dab20750d6685290132096025485843578012050c93783950076022c02b805900ba004ca2082392562080c29a877303ce0654173c427088e5fc20a1c00905ce0aa4195803b0116015c02d805d14be004c0a780bf14e22aec569803f17920af43298359081a07342a98817088e19041ab8143066d154e56c8adb14fe52f478781a91f3d10361ca805700b201740f383a90ee627842238c3b17b90d665698a7100b601744d58ad914fe52f47cb8f771f3246c44cd956085cf002401d808b00ae016c02c801328824efc95882030ee622f460d824780ae0174223824708465b445e48a7115a6194c66c424780b601744d48a6515622ab43cb82ab0ab640f4793848d081900fe21189d8801300fc01d808b00b6016400b830906060d34373959528f20e6432c897903d2499430695a7057a287414c800883d300ec0db81b912d1050e182857a80a710bc3e4403f807e050c0294173835243120a1c0bf0415014e0a1803b0116016402d834d0cb20174009801700d651040b9805312ba306c26a8a91278e516c182969d1d2640d4323840d08461044b688ba51115050e01f820b017e00ec045805b002e0d34009803f00ba082c02981a3098a11f402c8659062207a40258a5f00d6306c4ae8a53061627349378301047212a494086bf0ef22ae456e855308f64e1c56c8bb716ce135c3cd85a714fa2b344358a83077e2164431885f048e20943ef81431e8e3ccc1738f26828700dc4aa97950286040451195b320ee40e439a85d706b219d438e4acd9e6a41ec845885720d1294e01d808b00ba016c02c834d0cb2004c4ae8017007e082c0298c1b08fa294c182849b0d765654a3c835d143a5e1c20996d115a62edc8184a538076022c02e805b00b20d3432c895d098a11f452f8e930952191c23d840d0822108c53596d1174a3fa2206c05b00ba26ac3cb8ab114ca29ac155840c92bb19a4bc788f30c6e166a491c7b523a212ac26a403f8076022c02b8059069a0e640f3803f1246135402d805d15224f1ca2d969d09de2762491c03b0116015c02c834d0732079c02d8659007e017452f80132882065423c96c4846f4dec848403f8076022c02b8059069a0e640f3805b0cb2131452f8013002e248c060895d13de08dc4e682bb060200fc3c08a53231e105c0d0495d8076022c262834d00b2016c32c89230026030402b801712ba0024176855928f20c3c3bc860d0d7628841b540098076022c00980c113b2535c00449d98552016c02e965905722ac24aec2dd05ae2b54adf94f52b4d248e01d808b00ae01641cc81e708fa016c02e8a5f0026005c029819508f612a4182830b0dce56543c0978f088e02fc4ae835d08465b445688ad3159a40c21aecab113522ab43cb82ab207a40fc821835d207123163928910914f3cdc23f8f3e8b0f0b6ca93450f8b0a401a123c85910be2014453850f048e23142c390a08a1f404480687450a1d23162c2824690d727641df908d212a42644628745124621aa4ecc85910be1ed445388c5214a276484f4ccf8c065f0a562c7a915890eae79b8f0f1e86519442d87b707563c72583cc2f08a22c1a666d1f50f521d444884cc79926114458f416b82d6) (ReplayFast.packedGroup 6 0x1a1ea7c908c81cb25dc19180e485ab4b9c16a82510ef618343438c6d1836099c5db4d73897249c26b8d1d316dd35b6124827e945713145154d6b87ce00aa5e6ce8b1d923b1442b8ed8977756945dd4b6b9ac62dac6a684e11af12eee5dd8bc126b22f326accf9b216e099c7674d3da8363e6a69dcf9f29f2425269bcf9f218a099c7694d33a0063b1ca43907a9a63112c2288b569a5f1f0c12a970b00be11223e6c4c524e1037606e87cc9a5b40641308ee29a4b54a41874cef8ee6166a2e9c7710ba52e965d28afa960b112c5824ceda8f20d3236ccdff25fd0fa61f486d899d3493c2eb94bd0e3a0412623cedd202e09847d44b999f8a409c1308ef282b3311c0ac941b1731337e130901899a7098475e4cbd87663c8265bc91125b1323e0a88328946728cc228967898ef0c4c2b2855b2279311e7da94ab21dd2ede6238bb718ed30b67818c4704ce30b2642c68724a531b68af8c6c820b437482e912f020a449263bcfc71f9d31b689884812279311e7f68fe51f9130b68b09135090a456a0eeca1d03b9306e7828ef509023bf2487cf23121d1a2ea8a969d06d60da434595b698274d1c7ad44f3832a13ca1d1c3a306992f265b787c708a224aa5e2c67b18f50eae7e78efd04c240ba19dc3ab067631b25dfc7790f0203425dec1fb273d045608a9524976f122c23f8fe6974b2c9c1be8b188447088c64a4b99a0b6436c890810522512e361a38008970b08545bbc5d91b5d1e163bc87810f0a034216fc81722ee0b7a4c1c98329692da6b4e97eb08f1199e66d8cc906ee32fa1b3cf1b25323dbc2428f648253179c1b381290ccd2d963a28bea966b2d8c2858b0295bb2dd473a84628eaf119c3ab46558f4e19543354ad18b6623ca55cc5092aad2abe70b8da31ba5239e29191c111cd2ab600a956682e305c44aec099282912fe25f895c89db325458f8c7b2ed2323a25dc4bb09d92a9e3ca8f5500312a6633d8c48952f2bf42268bf49523422c844873f21092a2e0fd8018804b00941e34a839d9e3e6c85b897b21212a064e88abe94ff42446d18f9a94fb07dc1454a7595f62c9c1448b1894e32c6c57d8383164d178e00b85e30a1929aea588a971bed299609d8a2e94bf19ec5964a5397c20e14646442d989a325c63d8b1f085a32121dac3c3076a26f2511c9072a82091a506c1fb03e22b82012d1a700490636285818c8fd7497c3f5836a94071584732822c852718ec14947178c761c5a4f0c5cf220917ee2fd8228920f241c5458bc506ea2ef2123cc13048d277e286866a93b30f9403449bf9d42025474b49bbacaa3a624dac44701c24cca4cbc0b3132d26ae48884629337609c5f0499183ee609a4c6cba115c62e644bcd81f28f50b7e32280e305bd25d69bc8e9892df163c9b149698ae629524aec77d0b221b7a4adc0bb005515de2bb920892831824231493f821e0bfa49dc9bf24e123ee09e8940917b16ac010488f92ee4cca445c0d72c0d21ae2d584408f1b2c3c2288c3c8f171144592429b86d60db414d898c8c8f14e460886470b4e091a38ec5090a0e277a123c2471a620df46af46e7a4861112364c5451669161e2c38b771aa60df469646979aba13f46ab46478a7230442d38c128baf493ca5e90f31ea6120c878458796ee0e0c1ba8d3a8a273c54b774453a0be449c8178095223d10c6608845116011066b8f844d2d6d103649f8b58875744aca5e8fde83d307a4225845116d10b5e16b87c686bb1ed4aa2433ba97a3f742428fe285b73ec47c38f79012a3eca16bc44b1979098e4eb8ce519960e0c5fb42479826308211cc5a7077105ce17896b0829f1d4c3a8863e82230f7cbcd40f9889a3322045caed089a2efa03ec44524e101762118ab080b72bbc228962080130ffc0044013936a4042004c00906820fec009403b80023704717893b1ba5004e00980b90075016632990c68077016400980f701f2002401d805b0612133409f87832962385c7098a7b297a374a02dc00900b21b8402d926f12ea0c045c284cd099240d43ae89d70862332a02dc009002603dc07c807d00761c0c0558e7b002e00ac087830e80b302dc009c0090682004a01fc6531e89004e0098009099a00ec52f803f017e04fa01fc0090e06004c0a784cd07f60aa401d808b00ba012c05f803f24de27bc1809725206a05cc08896792132194c848403f8076022c004805b002602fc0a78703099a0fec15486e112b600fc6168a710ca65c9481a967880af420485d906f2082239485c401380120d0426484cd07f600ec00994410346297c37087030662091c184926f04720c04b328537170a2b7455c924d23a6331c02b839b000252c4540970e80af49bcb328cc714be00ec11c8537249a022c02b80132882016402e875d2cb2098c20c881713a5098e16d81cd06d2144c13182d708a2112cb618b6485b722f40f38513032a0b5e131865308a224ac863426396da353c6929758848f002402d803b07f61334264808b048e25e40008e2f1c2e5c346e942478e0600ec04583411d260cc438480132882068c02e8a5f0dc239ec1878a7508ee091c60d833b2a6e1be44ae96250c8a29ac53f83ab12aa040c7ce90bf04c6402a123c30f00ae017416b82db2a6e064c1b7895d0ef6091a16dc9bb1cf6199c17f94570ce22e345068aa72da65b9413184230f2d023e63d8cc70cf5)) (q (ReplayFast.packedGroup 6 0x2ec0568153080233b4bee971704d1054e1f284b9032200ac177813102a5041605f835709aa005c21280bb015a05540828309060209e413d8def080207341f284b9144d041600b80bb015a05542118425020a0fd451b813130020c3c0e882f3022e4c84a7a84f323a6130c19c85d31791041600b80bb015a05542118425065a097c5c28b870ad216dc1f9827515ba04144b492b70f2e26a46d182ab2079041621285691d2602ec0568155061e40d46cf969d020a130c00e80690d12174c38682ff03b255249d74b879d26005c05d80ad02aa097c13f8401136e0f9425c896923a604146cf4b858846109400b8b870ad216dc1f98275170a1824231953729ea2ac25c3c017017602b40aa825f04fe100418989b707ca12e44b491d3020a363a5c2c4010ad209d4aa48ab08d9f3e4c7ca8fa51f3e3e443a1848b0cf21b3a4edc2f708c525a61cd80170d6a1f4a1abc017027613141e49475084602fc05d80ad2e9625a4937830f1a4a1d9400482f10642045c9918b752e2e31dc01594f510ce07440b7806925ce33a46f1835692d302fc09d8b87084651d41e4847d0346005c4b486090c325c5c6929519289209b413c827b29ea2f344ed867116ef37ac5c2802f16ee085408088570256423c84b9005207a1f541d885570b0a55725bbd07520da40e4800906b0aae4b141d8821316ed2e1679b8f331e3a3c9c79d8f43075a158c5c2925a9bd73d1c83c81011bd5276eb8b847d0346276c23180fd0afa37ac1df802f12aa04ac8479097200a41ac81e87d50762155c10886792ab90efe79b8f331e3a3c9c79d83ad0ac60efc0198215009e4c2a6f5cf4712aa426a4b4c13b2e721b243d88c7703a60cb43b286df12d12e1e1018425037651d40c78deb170e1b226ffd0ef1b463ed26fecbb71be7368c3f54df184e6166a587cb0f1b17142c27f8d8a9bdf02ec0dd819107ca10026f5c20318ed379e2118aad2d7931de0dd818f032a11ea5c3c39528ae2e1c3d48c76820b068c05d80ad005603f44aa81048dab1b5434884c30ede5aaa083c107098526465d08c8b1322328a6c3cd871f3537965f98bfd04422bf2697c5e12c7e4e525d3c67b174d335e697840096633e7c15590448db3338466b8ccb0c521b62270c4e1166104a6094877c89c3335c6658ce11e0e138219cc3391bc729dc8404cbd8a2632f47474ddf822e474a506c1f71419376e65a93b319c50b4e16996068f0b1dc43c24b5583f6582a51cca3906dd2c06b5b8b0116aa0dd45884dd7a212443487f9107090213645b54dd587be19042204dcb884a0172697d1771d6521de8bb88771a5d30de61b90b4983711143e18c1a9b9303746e3c5ab10d9371685d8743216936a61fd827e896f1b140a48da9096d370e7b58f13293a3d9a61ed15922aa52747ef4c2ba17a3d0424490c8961f2c3c6108c3d09c230aa6dfc3c900b933b696c923319d925dea8e819512ed36f676c8ed309023b426dccecf1f364274b1e90b69b6b42ec85a8481216531de517847a862731dc1898fcf0aae3f2a6d7d0f326f23ee26d0c183001104166b08f9480bb04140c1800904e609e46d082a900b902960ec84470149017615c805c977f1ec426a8bbf09852e361a28b8c9b4f03742234da588fa30b26d0c3f50209367e7878da31e6d36662439090949b00ac06e8a4c9a7b426ca558fa49a6334c45af4923a12e53e47d0433983060024139827904be4244804909d1f3634f419c847d12461fe26cbc3512ac534f612f82791a79364e043808500112aceb7f8ab29b1f3c3ca558f36905f23f447a87e7105e05a4ae395d29b133e9480982611db1361e85d90910a2a42ca082c1050e16108c15c82bb020a0aa41f98d8724662ac26c3c10507e6108c15c82bb055209d45584d739f2a3b241d99004998b535c6624a618ea2298261ac7510ea629825c5c73705de51e216ac70b061a04ec16a460d9c2e0c54a0d8dd2820b02e4082833f0802108c05782bb002e04141548341067a0cac8bb92e715a62b641ee83df07c2135430688fb0d5a1d92584c76926011e36039960484731e343cd8239171611440f98be7161230d211cc23915f52e2e2288b8a99d32b6493892e6961b0f7c2004b0980e6577a11ccb0915c208e45864aa5994e142c5f4476588b24c8c6924333954a2aca166c3330599145e3b28516970f0e542e98ac494670c0cbd349eba97a05623f5d0932136120484a407d80fa10020a7c14f0699191eb9a85d789065cea19dc033006e3a2216ac3030211041615c810482b33e5484b82671d910536a5e909a82130c3c0be83a2820b02e430f801705760aa4082827f25ce100430e80bf017a2b4c55d8ad90a720f7c1f08a390fd5041630f801705760aa411d8001020a10042cc89b713d64be451587b1084635cc5088965021215bc1828463017e18c44d1814d04be33a40ac414d98da175c323973682131664033801705760c3c05780bd170d041630f801705760aa4020817d061a0c0c05f820b1cd6187405784230802166403389b713d6268c0158a2b0f6204240a6825f02b22edca5e871d020a43ca0acca3302b105364db8599029a005c30686d50c624be411d800105760aa48bb8c6d05aa2b6419d4c6d8b0e204a616c30f1306474a4dbc9b70f85306e221844101c2520a4f5c9eb080125de929951d0a7e264a16ac2d51859) (q (ReplayFast.packedGroup 6 0x1034181813902760e8c19187c300ce1ad40c881b903cd1036111834d080212cc26a86dd07c612e42a588f3241e1032259c13d04460d3420080170952181c30880bb24de02b418782ef1ad6584a09ec431027a12cc3b2d669282912ce09e8223080212cc2a5c34d09aa0e8c1f182f111e512ce111834d24de591a09ec22304160d341cc8401002e12cc1848303093a04f409986070c2228742a8882f0f9a0ca40eb81df02ae152c1b489ce89671314111834d08020f4c21885ed0952115430386110eca226c18082ed2c262b14259887114ea37fc569c44d17c231bc1448c8c896714e41bd84b2939f4b9c29c8abe913749bc1874765898a10043e185dd884601f2259c5ff130205244e784b300e6226c5968afd260a2cda206c3a10d210c6e6a9840d17763532111cad30656005c2ee83030446080c6f7831b09a9088e170840122ee108c3b284d507c612e447991d305ea4b9c1114765898a1d922eed3bf0c22100421880172a5e1772569c611080210c400b91e3060200442eed3930aa212e4afa431b827650ac22c422384460c6a25fc5dd097e2592567c395199a5f7252ac56f1c165ce4364982914a92b162d98b0c94ef0fb422142fd80460bf41534a53a0f63cd4246908494371dc46774a0f8c2e36fa504c70307451d3625184008e6307e498d80ec8b2f095cb8587310b2d1b5626a834d007a1b52377c7950dde1d324fbc5570b510b369c9863b0599275685e8485219110c630b8dca85cb07a451b843105c9002e3e2800b00f127460c88118927b086c49e49358e8224d23a5c7930e95079615581e493631ca41b640a3814630ea4cdc01715a91c9e00b872691cb0abc472464181c24ff21f4c64107d126461ca8ac492a707644a942d38bca0b4a4c6c21d136125de10d8a0e92e710944ea495d8f225a6a4a6c21b1299003e10d800e927b2824b3849358aba24d23a5c44f1279137e26f874a8ddf07dc37746a78f4a1a9a495c71d2a2d189e495951709fe358ca228d7c8c4b189431387f6923f13fc64f490f8ad218ba417c33914991f1e68e98271a3114de4bb853724a51b666c58c4109fa30e2345c5b707ea37c2333c5b70802166413f44f3817e585a1abc9d7157d0ce61f08da6805b026c1ab802c833b2cbc66c409b884a372c016832b0cce13cc004809b15b204142b4928307e65f742c489730142108c0ce4105880245dc973409b820a13cc0048667005a0cac6e58339013647dc9198cd686732b4c56c8a3716ce336419c85a70f322cac0f5954f028e20ba333c4f3005a04146e586670ae20fb420f8adb0881199e00b832b1b96199c63880090bb2100430e83d307ba0f7c5f284d5157e08e430c8467102108e611c8385194a114459346678ad2106c1f997dd159e2b5a30ec401136e4b9a2eccad321024adc53b44f3867a00b2145cd1708a22d2204dc3950bda26444c68dff03ee0a2c279837928ae026c4b985d3158a13fc63944f393362f9a145c79b14a6609c14584e18656319a25ecb1108a230fa04dd12b1b463f7a016c02d24de00b46e5809b07e60fd41f6810504160c4c1a68399084612f418786cf0082505c4ae8e6b06464b9c6d1908f207a41ec8359093055617640f244bd869a005c181920f05da40d497394f514fe2b6466383dd1a4a507c2a08d3f13a25b947c9907b12f63b1a04dc02d24de026a0edd72f06d60dea04dc02d020a005c21284230136495c20085690b924a0c20d97dd0b1621ac0ce94f52bae0d320cec797156226a453b82ab15b23fd41308eb88137108c21282a90c3a0ae4004840125062ac2016c105041617b400b842508460674016822f0ae627bcbc582312a5e2ab456d809b149a076c26a961707c612e42608a1b13ee474c04c866709c1076e11784c507d614fcb9c930d08f613ca016c19d0846109412f81052d02082c5578dcb065a2ab40ed84d52c2e0f741f184b90982474c04c80c1005a12f420687c716ce5b3c3d08451109e2bbc21d8b4c897b2ab4b0b842523a60c3c21185ed002e1b6425e89a31bae275c39986091b8630f423196f503520bd42cdc373181d12f621185ed0a6e186417f89d728fe375a0edc4c50eca54bc099815d12b906762118425020a082c2f6890f045e27bcbc591bf0b361354b34819d097a1a2c81a809909c2076c333c91f1c490676487822f060209ec0ce459b921e08bc082978b01362ab4a97820b098a166c196815d01321ddc3bf87590d92379a2cdc90f09e70c24a3a419d820a5e2c04d89ef06d206748df8423084a17b4200806b24da13cc4d4859b06f6199c580879b2aa1243e2118425020a2c1426a8dcb155a585c187890f16d20cb456e490f84be474c53f8d9f160e243c0d48abe960b108c21284c5160a12741968764960b131412f8425155e041410594750266372ca97895d065a057256dd4572c5928de56d8451146d2b7699194b4946f2c1456d4a27840e3baa4b4d7190a1213ec585491f960e10345b7837f09fe2daa487d7991ae11c3612f8a7e8d1319ec60c44f3802e0fd493684f28b374954587908489e7182430c94570ba6166c233891e86af0cf4937433999b211445724105820a080c1ca80bf06ae135400b8339084a02ec056980102aa00ac1f28009080215a448e97dd0e1a1ea448784c286730cf4082c0bf06ae005c08284d5069a056c00484250846) (ReplayFast.packedGroup 6 0x5e1cb97962d2a920cf4182815710d6054c1b582e50bb10b5616680a10137006c13c808901350b3616682d485b316a4a67850e859b005c00d80a104fa5e3c35682cc85ab006c050827d2f1e0e8413c82d512860c3c34784a885ab006c050827d2f1e005c166c61111e61434345429b8c12243a12cd6dd29f508c61ee886a81430a6c12c80a10462006c35587510ea615bc00b8609121e118c288827e853710c4050801b068a0964118832d067a1ec473d8a5484b3028400d8345068600b211ccd3108a2567a118c01b068a0d0c185802c82f3147c3e39827115e1b1c6a288952bd5055e05d974b015a06420a7c1fb1461028600d8345003617140a7827f07425e3c200834306020c2c05084d507c612e434888f28143006c2e2814f04fe0c2c180823107425e3c200801701420f7c31c882f08d223ca050c01b0b8a13140a7827f061610c4184830108020e8430380a10c765a1ca49939502ad0286218801b0b8a053c13f830906161004118830128ea131423e83a10c0e192412f801702a6524c050842302ae0fac50c853f0afa11ec07e8aad03462f346f583bf005e04ac4aa87d7212e1edc4fb4157884610c423e840107ce54bc47981a30ce22ddc5e6414f80361714200814f0c7626da0a7c01b0b8a10042cc88f300ce09b4166823b07425e3cafd861304be10c41968343136e177426283dd13f612e40ab8179060a3a040c880bb05aa0d5c0a74191802e00ac4e880c082f31a448e982f705ea108c2f6801713463a0401580bb0b0e0c6c6d78aa91255055e186892882a70b7406f829a829f2944047403d807a425209ec9751d91042634d8cba811f376c5d4403da6f23e7a00dc03d0e1600f4381803d068e006a030c48b08fe430a00dc03d06620d0400484cd080213243849177003649bc03092e7011e40d464494570efe32146fe40618c26006e218803d06820024266840109920cc48bb926f00361b24973808f206a0c0c9298df30d9d006e218803d06620d0400484cd08021324384926f22ee002433692e70f1218e4afa801b00ca018421687d3206900f66d08109007a04f43a9814f14c20c2c12c414f8212053c09e801708021d4c3a8856f06161aac197810502a6118c2ed8aaf097d054e5578590829f04f4084856f007a10c400b81532f860d6c567814e82a71004084813d0ea61d442b78017060a1ae435589410b3216441ca83a2827b00f4084830b08625f7420083d31c16131436480172e725e1c49d84a7099e15bcb16869302f24b9c2ec8abf027a33a411c83e110da02ec0c8882a8213368401e810908620b640a9817d099e132c0ab8477061e15cc56d41099b4200f421882d902a6133c26581570212106c9268473002a008c3de80c08213054c197840122ee132c26782d902ae11dc19f84310212478c0088015249a11d429f871f283a59ba0abc03d067e0cbc267817d23a6023c8e98733007a055c96c926f0846361c6ea82d685b300f421897dd02a60cfc197817d099e40d40478157a4de04120a9c02d007b368401e830b02a618ec218856f002e197428686ad061a1a1434186610c6e18e434984010c3a26dc55f815705b20cfc265966f09da006c40d92392a262cc42eb8d9e85b3198431d861d157e1dec3b9834d2562108cb128adf09e22acc59841578f024f1c19481572be902567ec8f7f1f1e02547e9413d827a31520a9c03d02a61e9c355866d0b66183a0a9cda102a50a6e14d82d882a700f418581530b66198c479867f04b30c545574153807a0c14186830b0ade1a4c9c9815325ce0964a5c8a09099613b416ac6471b3d09669c983a12f1e0c14186830b0e6e0ca40eb974b06da273a0a9d3932f1e100401e830d061615bc00b89b722ee166419781790d061ab4bcb84d508463a044d182590176054a12cc259004e2accb9a42599a6e1c7431341798ade25dc51586bc807b184c01e413982f2002201ecda1007a132c218803d027215a42d986630cc20b54197817d05f2096400b830f08ee0c4ca5791d31c2629ec306431394f21b7c4f442f9807a04e40be82d5067e49bc33086630b660c3c23b91d311e6009c18a868c85ab0cbc19f8736827300f426584cf065e05f419f815f027210048bb843104b20c4c082830f08ee32f46268c9718f60e0469942598176478a111cc49188a2f5c62a8a4718a504e601e84cb099e0cbc200917702fa0cfc0af926f06260414187802708ee32f201ec13907e6005c09c85b30cc6198401e8223098a23ccb0d86d5069a0e5434642238ad208ecac882230002118c1f98958807b04e41f982590272198433185b3086200f49df834d073223cc17880bb074628bc90a82d4807b096409c86610cc616cc2b48431002e181c479803d069a0e6450e839701421034184842313520dec558403d827216cc12c88f30c0e198433184310bda4ef401e97e1039a074417c9267014249bc211835914ea2b4c2ec435984822ac44d491f70f2e2a741ac87430a2a0aac8214259827215a42d980170cc6198411184630476000412c8a6509a9096609c85690b66005c33186610446118c218823b000209642068e81282910369378a7884b308ec00085b3002e45fc12c832b064a18fc00d801d00be0e5c38781a11479088e11d80010bc22594192896e827b2e3c6298c4f0f2212da09cc401002e088c1a68399027a)))) (q (q (ReplayFast.packedGroup 6 0x2dc03b4469ae72552423443f789d20fdc25f8c268a2740640de8ee28253144c0da8e8e80ef02e42be833d068a0cb4050825f00f60204073827f025226dc5228a4b084a0f24255820700ee0d6c13183e70ca6050c13793e305621c747cf412981021ec405980ab04fe02e410e825f049600ac17994270b220fb45089271098a04a41688c2d04c62afa094c1292631164603d808101ce292c20084ab084a081c03b835b0b22050a1b5c36b1abe0e14610415d80ca05722c8c65307cd081e10390b68afb028418745739a4235fc4868bce87cf0f9c7d142079f363b3c103909c86b73b54850805106b5152e059821882af055c09e958d26f2081c84643e79dae081c851426fac3e33420bcc5ff135e4ecc5f795c51961028612f826d01420aec2b9832d068a0cf41808a0704de02dc212847d2be2501420785ed00f602040738423004212a422a83e724aa050c262968102f2106622583e588320f946068373182d0f961bc837f1a5505e63cc867b02f10b669869739132509be0508301068a010c10b842504dd01de76390871e6a01dc83e40a184da097c1178301280a0f9416c83c908fa50144fa80e70142152a16cc22f060250141f2840f067a0d14196826d00f6020407382d9084202dc3ae854b24aa161c6088c3707da5a141bd9681097e08d422595572b3235221f2c22f04da035caf895790ef6529a16cc301068a010c10b826fa80a58d403d80ab0802135451283e51475028617c826f05b25f64050454ba102400c763908b210e3cd48b5802f07dd12c63a184b1219d14ce86387412191149e5658cd48a1f14bc293860089df26941f543b78aea1bf41db89c089db247c5f4407b817201ea256c2f3142909be82390cd20ea425c8658f4309222392042c5d104dd01ee042807a840b1b9c16f407b89a601ea04dd1d3189901ee1a1820501f6035406c807b0092482452e85332cdd01ee19f8205068601ec07d80d901aa47e40be84cf010212b41fc9333013647dc54e96fd297a3c3c2468240895b08141a1807b01f60364a0291f9140a020404d92e7065e292204dcf73153101ee19f80b3040a03ec06c80d523f228140be8343099e057c040807b07f24cccbe197bd2c0e153407e832f09da369423f8a9d095a026a276c41b2f4230d4b68407ba80a08148fc8a050686057c073832f14924b9c27681af00f635ca276c0b3280a08148fc80fb084a005cb68854d13ea0bcca51407b9b4601ec74c44bf8a12141c60044b78aaa194c4ff8d768967296490d447f9b9e2f1223ad6fd085a5b041b9844b1a69086610c8067005511ce87d9113144e3ee2237c42114ed11a600b8a38885b350c2258d4e883333245fa8375197d105e39195d0881b1e1426140a181423b5a1f4d16307d244f42ae913a87d315542ab913e87cf3b1c801804f20f63b1cbeb908686b3463c1ac426f8aba09ba1f0cf9320f605949bc43bf89fe37e21d1cd2f2a910e8633d8bf2872f158c3dc436b95920e041bf8c4086b73b5486596e11f4107962e881e486b318c423143578c9656e218dc7e5112a4cc4aa695ce829f07f40a74313a1324de47d142f9a13640f483588e521310b960ef811901b90b668009011202623947fa42d5a10a4324863907311ca411202bd0b921024104157805685330a6415e428d8d325cb20f0c28d0137480c745408b81064d2404d8083098a022c33495fb0b66297409d84a9061e34945ba9612813713140458083002e07843b78773013617142d985bb14ba54bc213809f11f612a4692941d09de105c4ca42cd94ae59da11ad55719610786041801703c2127418182350b761544041866a846b0c24a46972d0cca15ec4a1850c83c313140458083013617142dd8a5d03c21cdc00b830f05e2277a105c1a504c20b6a0f0ca5d05c60cacb918d25284a4f8cbc5845882a3337c7d740a19d723b1c76c88e51d89022e0419665269613342678083002e026c2d985bb2e4616c44d080bf011602841a682a908fa0af440982d52c8e578429c890716022a7403994ab1d31022e041809b017e268400b85b12e4616ec1f9859d099a133c26282a90c9211f41848235060207841a682cd01160ad41b5853920f6039684485fd2075022e2678083017e5a0410584cd069a087c4d09723055211f400b82b5015e0dac02b8151139a08ec072826b25f6471c40680c30f1e21441d3808b08323b1c7088acd1e6a42140b081a70fe10b564a18a2081cb0e6407284a9022a109a0f0c8e3277a18e42868551039a11bc8f58427015e0782166cb7924ce038c0ef93331399028617186f0813719a4041c0890106006c050843107ea1324262809b1c160c1413993c70ea61d442b78693095609e413e825f002e0cf435582cd0c122abc55f846301a20fa4321819d04722d9ca49837303fa397c363828a8137020c26480a10136022600d80a104fa09e40d7827301061924255825f07ea02220d7c1af1f2a156c84b408985aa022497e87f90ff61ed43db82d921424744807408981123e8216ad08d200a474441388c9299e425a166d00921223e6c84e8c8725f902267cb80891eed055e7d09379212d054e84d93791f490226ab694ce8107006c1a280830036028404484d48107006c1a280830d720b52041c01b068a006c0508279010601fc1398431002e0fd416686c92e720b542b784a70936) (q (ReplayFast.packedGroup 6 0xea2043c08708ea2ffa043c08717fa18e424b81bf17e9021e0438afd2ea61144458981d0985021e0fb808108ea021c5fe8bff17ae169c26d84e517ea03641ee93212d862fec2628bf709f6030a272c79f08964c244fc44db97f20ea4b80955287532fe431184290c7219145fe8bed07261e7c1d4845115fa01ec06c8b8108ea021c5ff8bd70d8a169cbaf9541077223f447a83d3113222ecb61947109b62fea1d4cbfd07521b142618afd00f62e04ac98087115e2f5c47b84e38b4e296a1d4cbff07522bf403d8b8108eb11d40e143a987522ff2261cbf50c8a2fb4064887d22f622c4a3d447588ea07dc24b8bfd0752112c57e8bf501b2171c60084bf2bc6030c4579685264222541e98bf926c20cc45f74497810218e454b44758cf60d045f941c3899a2fda043c1c301022ff42258bf501b251345f9808717fe193caab8bf907ba1314b61927d17ed021e0408bfd08962fd4a268bf3010e1e244cc84cd17ee01dcaab869d097d070e23a81c317fd11d64c3843d867a2fca1d4d753116245ec1d48bed0c8a4fb45fa43a988a2032443e41c386920e820dfc08115fa1e6c4c3955117e601cc096c33d17ad030e31c8bfd0f3e01ec5c081f70a3622ac44e843d0f0202cc06185c71801030e2088bfb082a100c4cc8711025a13945fc8455134d0296061841117f6029400d8bfd0f3e114457e807b2f224dc45c083d317f207dc28d88af0386225422b95cf17ee13345ff40a5882626641e483cd083e2fdc417801d07da0fe42239791102e0294b038afd08a22ff4bab97d324262ffc60087af17e606fc27b8bf0818700842208afd08a22ff41f6801b81022a5c31c899900362e042678bf7018613ec25f8bfb0c260a34a0e40c389a62ffc2658bf90d8a1e6c2678bf70c72020457e81fb122622bc47b80c32fa650ec600412d880610445fd871127e5030e2ce86ec8037020454b863915fa07ec0968bd700e6006c220841117f6030c5fc84c9098a2ffc5fb84fb1226555c4578bf30fca5fb4112c32b17dd030e0408a97025a006c4b88bed072618e4220841117f6111c0618afd17ae01cc0fd81492eb22fcc3d7807517fe1e6c8cd93310b3a1f843f197d3242622443e488db1802517c2f6947109c61bba00dcbd70c72020457e83d307ba2fe43c68bff00365d5a096c081152e08941ee812d17f1089631c85c527262fccbe984410822517caab412d81022a5c31c85c527262fcc57e812d17fe05ae36892d482d32ff40408afc82bb1e6c3ca8cf4828b0104104832b0682153c05b922707521e3c3b8877300f6046c040814519462a945d08c69194e221428c8c9b08964dc4645414586120c3403d8081028a2e445cf8b9316fe2e8c1c9862b0d8e07c44be85ad11562e74a4b8a331729051603d8e6b0236039c0ae8bdb18d6142c51f816b0b2256bc6328141028a0e1426284c3044a318c1f68bb682bb005c08d81470b220ccc2d881330a99018e00b807b015600ac04085a90a9e039c0a081d702ba018c2078a4b08ea167424b857d03ee10dc0b485d70fca1f9c41788af11fa171c28d84931549175e2d485d71946112c64545d794fa52143af45b180f6002407d45a98f3e21ba2c8c1f712bd15f65bf8b9506f22e3a24bcc4517b60de4630447588ea3a6c7df8f791f5e013c54f4475a6f243e42b284e888e71b4c4f14469923a219a22cc27d02711066139813887ef1a6cb1195e287cf0b3c4b343e5806247221d1c463118a37da1adc08101050b9683a8ec504ce3e42151c1d905c9076e1a68a9505fd05e6192825682871e6c53e41299d22426203bc34500ee01f40bc80b701560104a0280b904ea0c2403d8303067a04a40a1968b016e109404084230ad20e8cb1a807b07e6135426185d31562076c4d44143802e58d40a1417980fa01dc0559635280a02e413a830904be0c0c19e80170252103c4fa85bf0b6e050c020807b016e5a2cb6880172c6a167404083f907e6135453f84c30d7e1dc43c0875726e20fdcb7e84bf1445050e47d83f32d0504a606b95f12bda55e2084c14309ba0f9203ec07702120c242128423016e010403d81292d965a2c1968a4504fe097c03e84ab0d9e368c3f5906b21263b2484d8889212d04a6184812882130cf4a0280ab017201dc020825f00f60c0c184801704fe0424b6889f5049600ac47d810d02f21354ba789d3084d09be20c814282f302e4a0296d113ea005c05b84210a26267c1e580172c6a01ec04080e707da081c5df835b120a0f9c1bd865308e65c64b3c4109861209fc11d832d023604a40848a45065a09fc11d80b900f602dc26a974f0eba01ecb40808102f20fdc2ff826f135e112c5348cb2821302e403d80b72d0202041de851307ee17fc131826f135e12fc3cf8a690212125a094c27f0156010409442598bce0a8a0bcc17907ed04a60998219094a100203bc077025209d4040856901722b6caf892b708460084a028425016e09ec12f832d067a0c3c12c8733248a52d422c91d3157e11d46c34259861e15a40408469296a11648e98587157d04a603b827b04ea097cb1a830f016602ac00b80e707f20fcc25996830056045c094813d2dba09645514513884a1d72274c5131f5d08762128754814302746b7407780ee02ac059875d084a182430c857d0142100410e827f0cce276c10c41299e423a3c027812880ef) (ReplayFast.packedGroup 6 0x180c91942b7a56e3a9409e42638c3204f615c82b70bc2219caa48571027a431484a8f9f256a218c4018d932afe3b4a09ed4f52a9215c4b9c86c90bc2219c15b92b7073602dc1f280e71b26100403b91fb084611149918787080a0184131893b07d64b9c09e426388464c8c26484c50db20ccc13185a7210d101625c84ee87cb364c22987530ea20f942b785e10436187c20244538ade02e4aa44405a95e24444a443e58ade0ae4aa4821b07ca4adca7a94052c86151a1f2c2b90ade552435887530ea252bc03d85e10436270c3be80d112ee165452543bd81ae266a003c6b9000d0e8e2da84ea85070a0c1bc933a86e31e4c22f435d803612fc2858ce4862b00c411489150ff2113c1ae42db84ce014401883e50452472c9db840503e61fe43cc94ed2ef10aae38884fd155504ee09d84a5282a027c041842684fb0554206421d98aa082e54884b10a65078e842907306a241120e9c27d001106d60da8e17061a074c1848dd31c6a38ac245894a83a70c2412f8139062906d610581b503c6074c2d841b5836a0c342108e35077a1dfc3c481e30eee0874a828e2510da38ac39f81e884170c241fc8001047636a20dac7890eee19b42e28399072a253a0d2c425010505ce080813383524b0a084c7890ee61e043308a62812b1104169844280c7489c0038d930102281403b926f00c6017430d9457002e1cdc1f684a52c8e05cc4fe8a1b0c15018e6c98a0500ee49bcb1a9405244e515c2e98017000e02041e486190846131439b840100420b6493889471a49001e30f80070ee6108c01080ab0f5201ec6c980b72d021e942b485ed0102501403192330b9257c42c6881b248a04244d440639b26001c3bb8076800f06d42b4847d0e66364c07383c90c120dc400b80b7015602cc21183f3098a133424b87590e3e1c8c48783a314ba349408d8133093a23ec18187372d06018c0d280950f562e642298c47110e23a447888251006001c6698ffa812b082c1558033078221643da882510ca220c04a8f8d207e3e2cab08f74812b02547d58fdb1b2e3f5a04ad4d1012a3eb47ee948b1fbd025604a842b15263f42155ce951d3e26fc751420ba97a4ad41558859207e1ed4441820b04c23b04ab08ebe84173fdc7fe948b1ffd06960d284d105b6159427485151dd2082c80e44979b26281223ac5630d450dc66c980812c6a02ac059847506e2133496c858d2d06489c5c5802a86e30dc4bde4475873201da0dac4f90eb104f60258e93027a06d4aa58f9488e717448db8daa84b7096c29f893e88bf18ac2fb917082f31de43b8851102f110fe9a788f8887b1e74acd443984e6002220ad4dd299e53bc1ed887b29cd05de3a28c5482e305dc0b844058ab6099c22f91ba8753156c22f956482e301ec0b843a184f201da044c08107f2022218bc55f0ca65f92112c65313c1070e00b8472837f15842fd40618fd601844ea40b1802e02c20b4c103005e160c3da88830c4a1fdca7785af080a033c21c40c18f4e15ac3a886050cc2270c4d5408b8102022a052cf912b624002043c189252501d613a89ec803701d45c0807b15fa021c00d845117f9021e03a8b810cf60cfc5f9407580ea2ff40528afd08a20e8419e8086814b021c19e80a50741021e0438bf30182029433d40c180ea3794043cbd700ea2ff40b48c010f2a07dc04380c1037e2bf4228807303862fd4071886d22ea100c5fd945f0e2210fc0e28746838705a460087952aa106fe0608209025b035c2d840c181822ffc5eb807517fa07dc5f6812d15fa029419a8bef047a57344578831273213245fc412d80ea2ff40b48c0127a2070a052c07517fa05a4043844b014903065eb807517fa05a40fb80870b4e03045f695230c56139457e96c9014b2fd405280d922ea517a060c15f001205a4600807517fa2f5c2d381f707ee2fdc3ca80c1115e23dcbaf84c517f1030603a8bfd2ea647ec57e4075810e030403a8bfe8183006c0408afd0c9205a460080c117f20524096879503ee147c45788952b9e23dc6d886c529b2554c4908dcd287601c42ab94cf02065aba096c0732bf9006e04080871332006c54b83cd16f22ab452640c182d230040df86dd17de255c5fb80c10792006a060c1bf0dba2fbc0408afd018257a409641bf837e030604083a100362a5c1e683dd237e03020dfc081010e0e543d7877d037e006c54b83cd246a105406041bf81022bf4112812c82d3021c18b8bff02d22fe40df847501024dc4b8141bf862e2ffc0df8bd70f3607dc28f88af11ee0ea45fe85a714b61dacb6443a9862e2ffc3cd81f70a3e22c48bd81bf17ae020457e807328523c020b4c1bf17ae1e6c0fb83a92aa653642d3807302d10ea60df8bd70f36021c23a808117fa169c22583b917ea0f4cbc841bf887a0c5c5ff81bf0cf611d40408bfd098a193c5fc435f8cf204045004317899a06fe0df847507522fcc18b88b710aa1e8c1af8afc875304b40df847515fa01cc1d48bfd0f3e5d4c458917b27e2071c78043a9837e11d41d48bff010e249223acafd010e11445fe97d307f2006a1d4c1bf15fa0896af48224837f02045fe879f17ee07dc0df851f116e215491392d517e506fe0408bfd010e112c5fa80a501b213ec8ba8bfa818707d4b544087810e030c2698bfe8187021c061807b152e2fd44bc8afc810f021c5c040c38996))) (q (ReplayFast.packedGroup 6 0x43a4248895501fa1d0c0c988a50ce2135c037847a801b0d4c02b831705760014180830b001a123c021804907d243dc77d90df0e8606a4072404980860aec185800d0eba0d4c002848f00ae0c5c18083c9012e1d0c0d48c33017e012433483451b02360c8658ed720ee168c072c02f06bd025e02182bb2111010e00683530e7e010c04b83c905760c2c3ae8353000a123c02b86692e4e360204bc3c906a61cfc15d830b0eba00142478057035230cc05f8421016e0124672866916e20cf41578d811aa607e416294471796343c2228d6880870d4c006873f0aba00142478057062e0aec18080430352025c080867906be242c0178ef31df2194c17c4097860241aa037c4c508f1010e87a90d10cf2242c47488eb104a2344a6a834f0e7e157487784270ca610d42fc82a90ba2490c82a400da10a0d5415d8043218e0c0483983530616144c03782a9056a0034822406f812e0aec02b866906a60c5c002830b00920cf4119806e812f194c85a406f8e822dec6798d5d06fe42d40378ed280870aec89b830121ba0c5c77b830b0eba0d4c1aa85570086015c00283090802109c895809f0ca6025c0d1821701ca40ac23e91d304da1664ac89177043212e4197832b095a13a21aac05721890d4e15d830b00ae03ac1f48005060241e40808353213604cc845412591da426a075c2bb0616433c00280eb024a06a41a9c30b21910496185908a81d70c2c845830b21921d141a982bb06161d7409280570cd20d5461f80b7017e012419e8345065a03aa1aac653219903ae5bd8d5d1b1a34a40758e5c86a70c2c85d412586160c5c76c40978ca61d04017855702020d7c2478353024a555c04b43538e821f543ec882511a253541a7835106a5025e329802f00de0fbc2ab874106be123c33c8163012e2094a6a8db3069e0d441a988d311b21a7c9b2891286a7148c2fc82a90b9637dc82e40978cf2194c3a085571086233447483890bf21a7c1c783550b9a1b8c37292e1122501be08086530e8200bc2ab80e901d601bc092816100e601b404b88c3119a5e0ca2840978cf2040410a87410aae2094a6a8db3071e0d441a981cb0fe220d404b85f911a6233c46c87b70d3e532ca3040978a5e173c3df87b280df03a433c8101042a194c3a0802f0aae1f543ec87d70fba209446887b711de53542fc869f071e0d541a883530a5214bc2e785cd0dc61b94a2888c100de025c3d942f991d223ac46885230bf20aa425f85290a5e02746ee42d584ca5f6a152c491074103963a086790d4623a407288ea842f00140d483171dee00140d482bb226e00140d48057226a06a42c2826522561d0432994511186231c072c82511a253541bc8522810b15fca4b40578ada09ec15d800506020c2c184920b241202fc05c82a901ca0fe40428217186e015a10bc75d041640d425e81a905a902161059089211640ec042907a81cb09ec2b6920924160aec180830b0612085c38580af13e616cc1fc84eb06b2039419f88e309aa1544152842681cb13ac32482a9017e40d42c380e505f113ae1e4808a89d3241c091858689b707e4363843c89a3223447f954e87772f3c5e383bb1781130e3a0855d12610e862b181010cf2532217cc2f920f50aee15d83a104f25c421d0c42507410e5e1cb922a87430c2c9378083046728141d041938aae064a002c309000a08cc7a241938e86122c0c94233a4de0c2c1848425010637041d0407da4861fbcbd38a1e801b1d042ae85d11ce623348c2882500190016002830900fa173c79d407d86160c247a3830100fa19e4799407d80fa0c2c1848f470aba08cc3a0860111a6236426185ed0eba0ad450b8a13000a46d434f842711be19a4679859f1e85130e185800506123d1c119807d06023c9c3a0855d0ba239cc4669185104a00342618f4a801b19e400644c3901e0d44799400586120c04799830b08420c2481a8004862f09e46d040058bda0c2c3ae8421000a027c1848f4704661d0403e8ce511ca130c15a8f29062e3caa002c09f06160c247a382330e8201f42ae830108fa108426884db0cf2239435188e911d62344291850f0c02194c2948f2b1ed200147b044db9e920c5c7a644d186120c0479984c386160c247a382330e8201f42ae867911ca1a8c47488eb11a2143c300852909863dc47978f65000b228415a80051bb9130e13d920d1e4d0b761d7857884670c2479a41938d464acc481407d855201f4024830b06123d1c1808f331e6e19e40c98da11d15064e01988a11e8101f6185830909860aa4180834504da09ec11982791b8201f404e89ef127a277490b82dd0326103a261c3091e6a0abc79344bf9dc60abc75e43238646292225dc44b2b2512deac988af11ee1e6c9d986c712fe4e0a258c7990a01125e03997c688cf173c25b445f88c6119c4b2875a83cb15840f24453800a08b2005c035133a5284005880087cb04b49664171836a05c2043c503010d0ade36b9694803f007c15b419784b24d32089c19709ed028e08980a2827b020409e43b583fa5a0403d8b5485cf0764173410584be04121cdc55507690ce64a6957685a312ec52742b98f2a16b215bc01106710a9631c85e284c71044010421b8b7e18ba09ed2b707360f946c9807704364adc1cd813d29ea02742128d93280a1c9413180b3056e0b4415c840112e6019c4c682a48573) (q (ReplayFast.packedGroup 6 0xc1406b95f10ef655e4a02836c8557364c03b41ad873a3c1c1bf859a824304840b4c0cd0102342c3d0807b176207d409b83a710a622cc05b8c052bba261468783631a11048606680811a161e8403d8bb103ea34341d388531166193c25d8d071a0a036405b83dd2d86301408e8d08819b04dc0b483bf00f62f041a08cfd0102353c0fb83e50556350c21695cd115e22b444a87e90662346c03d8bc1028e0e440408d4f03ee13742fb8d5306c635342f885f50f3e2a2454284c9016e352c60c96f526c21b3422d81892cbe0f5c1ea845d0fe606b406681210f750aae15586452f220f4c1b18d4d0102353c3cf974f016e352c60c8985115e0cc444a93611a350aae32280b70102353c6a985f700f62f040fb89d70556098c6a643e582d20efc1a083e4850b17dc980416980f62f040b4854f067a0824142854f244e343c0408d0b0bee02e4655428598b6020468585a7050a341406c85b082d333f41f78d4b02d231ec03d8bc10102353c3cc85a707720f4c40b83e882d3364c0408d4f0f32035c5448a8500f62f04073825f02d210b4a888645102e11141e9842322ea0ee4b7a805882d307dc0a486c50f325734bba8f01115e22ac02888f710f2052436281f72eea36c43cc944f2aa6248478086770b4600bc0b487c087df01ec5e080812e9e00141f7832d085a050c68d43ef98f60fa60408d4f1a8601ec5e081f709c90f9605c8cca877f35442a78d0c81f303e4596432398560c8c79f84811e8d07b600d81ef03da2cb21dbd57f00624d5a191cc2b0906123c861400180020c8a1d9c00108bd0e8e00083a2875b000449f425b8002096a1d0c00108d1030600080c0816300040584077800201da0edc00103b50e6600083b6872f00042cb4395800232da1c5c00118690b4600082d087130004447410f8002043a100c0010401034600080d086f7000430a437980021be21b4c00114910d8e00086a886bf00044b14175800205d204cc00101310d56000867e86a7000448e4317800238a2187c0011bd90c1e00089188603000429242fd80021c8217cc0010f050b6e000877c83cf00040f342d384be3682163c45127690b160c483be857700040db8ac10372212215ac3ed084d0a7e79a908520f60a7c7c942af925613fc284850b1af90a9e1708693054b046c07242a19e1e3ce47a18e8b00de0b6a147c37b051d0a460fa93da851f006c56385268513151c98c42599f420ac4865424383d6572a119c6ab0d6e118a10bc00103fe26ca075c7330ea63b5c7698ec7061a3a2c0758ec92356085c11982b11d320c1c09981011d8908ce7698e8b091a00dc1e2885d11a2218c4018ec70352006ca5991911ce63a647668eb9060e45b492142179dae3b4c764848d235600dc1e2885d11a2218c40182a9296639cc74c82b51d7103ae10b8ed31d8e0c3474581a90ea63b5c3d387730d2608cc00d82b101d63a62119cec713ba108405b8ecf10da0674158830b1d31085e7698ec7061a3a2c0d487531dae1e9c05f86b907f23b54767865301722c1c51b941f2e31085600084b90485074646c88d1098506f612f8da102d906d62088448822304446e34193899611da0b6c00525cd000e1a885610e8a17441c58843108e46143ff828f000608b207bc03510890396002830e812b205c3f7809481a718e440b89b4819f005c23182a70e520bf204bc29106d2076421f408da16e160c84e404f800a000415480f701ae034c04096d105a6222c12c804f011a01dc18282a92da2035c06981d92fd102360008cce809f0aa4b6880d701a607640278f9b1f463e8432985552fd202341908952811b03dc74c8fa101aa034c0738f77110202cc017898d1e1d013e03780f7009e3b5c1588ec680df15842ad90ca809f0aa4b68888b0a7a074404680cf00de013c04b901080df01bc04640cf8552039c07280cf037a4022072c2b100620aa406b80d303b2039c329888110e65fa483e89b92005033e445853d03a2025e1f2832d12a5023686582b1210d01be07396e6807750047134001800a01bc1fd8dd300760234717855b0dc2000411d8399072a367413f834d02be0eca01dc06f07f206d401d408d87f201ba042c6c7080d01be0028e7a80af12e4a80404d81ba110a024c08100f62e7a021ca5f00e62a62012c55d0cf200bc1cb91a52dbe1cec39a8859009a216a006c03709220e5a002c31705760014180830b00ae0d4c0069163008601248378301000a015c1a9800d05760c2c8b18043062e012403780370e821244bef885f11b211d42969169004901be002831700ae0d4c00682bb0616458c0218049060241a2024d7df10be236443187df10b2216c248867908ea1cd43508791104a36cc36397e3028e215c0f594d5030e0a941d6804d1dda01240b683630fc20214a69404d90ae5f8c0f5882529aa061c6d98679020208542488037075a01241b185d10fee0134268857f05410136026808d0f6501263638391028e040410a8037075a20f4420883b106223dc0e588c11b22553c067857f0c961734163863280870c2c1808005057600341a9804321b2215c02b91632fbe216441294d50922217c46c8679051211d2021c05705760c2c0069163000a5f7c42f88d910c61f7c42c882506a60c5c18082a521da3b8402181a921d1010ebef885f11b2218c3ef8859104a0a9401b91a321ca) (ReplayFast.packedGroup 6 0xc14002830d13ba0054abc94a3053e064407b8ccb184619ea0c8c191213103de399808f0abe078c07b8f4083c71234a7c8f0e811f3d1424690c6802b081418680050d6209b405f8343016e08ec00a808f03c652f47f5848d1e31078e05f82050d6209b41a1828903461ccc05b869304be58c41188305061a277413a8273002a08ec04781e31bee172c00286af0c02235446b88611006089cac797df1d11078e00286af231226dc14f82a1091a03de7cf81e301ed023e611808e802b09cc13a8205061a0014182826d017e0d0c144823104be005c0d180152132064404e94a30496256a0c8d03d053e41ac7ca800321290056102830d2e961ac418280bf016e0054011801d144a0642144c205060a5122136c231040a02fc18280052892154a118c2050d6e1ac43558343002e1084b8b832d04da0014b68828109aa0fe4118830528922a1c10286b1016e4b4c1a1814f0d261d8c11c8e5f25aa1b1c425828b10720dcc9a097271a4d09b600282050d6202dc05f8343084258c418689dd10da067426a83f907f60fb42558db884d709ac5378f9484d700e401a8f3684bb171413f423f833a3e6c76790b704ce2a62102c75d034f02dc0d241698c8e229cb9a41578b06401a07fc42506b503b6190854281d315ac1aa846280af126c02b40d3ad9a1e4437a4091806a4674116406d80da33f41a080d280db033459f80ed176207cc0ab839f109a206442787e510960e345148a2d0f4608fc6838149127205a49b695570cf600bc655806d01d208143e485ed034e03fc15980911b6d08fe26480d2840b034c0668b3f08a21134685823f1a0905a606680ed17622cfc218815701a60524bac82c718b6170c685415781a6055c655838106e6343c67d86b10e4a32220abc1571a161e8496a885111c2214c45980cd167e03b45d881f301a6114491284312e4a343c1bb94770e8a33ec6849761264a34120abc0ed1762034c0668b3f0f4610c411f8d0501961134bae834518b505063e181bc81db134c069c0cd167e07ec0768cfd01a60cfc5d840d3aa0e03b467e80cd167e050445787e501a601cc0ab41419a1a05a43cd80cd167e04dcb2589131a0a18e41ee84410822342427e8d0f0c260a3412e40d382d203b467e87af019a2cfc0a080d3089a316c8f48d04828334340668b3f0f36514c08bc1c722f9034e12f815f02d203b467e87af019a2cfca2997ed089a050467c8d050dba18e41ee979728aa0b4408b832901a64e4a076c67b02d203b42e28205176234340668b3f089a341431c97d302d6555c6878d0709fa0f74684841128a903b61028bb1019a2cfc0fc8c5b25aa5d640398853038e1f440764205819a4b5442988b3167e07e40b48d0d0cf6113468286390996341c3628913087a167433697d3283e343c27e8d0882d305a467e8d0b019a088459f41699a16033459f97531162238445788f708a2343419e8c5b0b4e12c43b58a5a82af0cf462d41218b3a06f2066c0b90077048406681570076316c0b4837f016e2f8a0b4c081192601ec5cd81f5263a214c45987a102d2373c28f4169816e2f8c9938985192100ee0b4807b019a055c01d81fd0f4209b442988b3040a0a24135897d1a1d0a26066803b040a055c03d816904da214c45981fd0f42147c225897d1ad10816066803b0512081433d428982d200ec6c98157019a0364144950f18090a2603d826d03fa1e84135426d8f4239bc1d28bd284d7214c459851b016e4c9c157424987024ed2102c44b016e30920b4c26b016e09240668137024200ec0fe844b02d21e841b183312d9e214c4598205184a26146b14205902e111416f820507be104c09e87250d4d09ae33d80cc849302dc03d80cd0102055c01d873303fa4b5442788f710a22384124826d0b4e214c459880b0f425ba452d86930ed61b0436186570bda17d42f88df526e20eec13584bb154109ae298820f042209aa136c5a703fa1e84b748a5b0ed61b1436086c30cae2ad455b85f50be214c2124c0cd0076555c33d8c310896171c1318d6681f7013c07d4053884213c201dc0cd0cf6033404081371a1600ec1ce80b72cf100ee04080531a4200ec03d8081179e4b5442788f710621f943d18291099235fca3086c712fd00ee03d8081179e051c96a884f112a214c3d181f5071a35d4aab803b26c20f4c40b8d65085e072c05b81a7185d014e04092d510a622cc42788950f46555c1248d65016e30bc4c28d790b8e1c8ca12808101ae02dc6178d930c7a4b5442788950fca212c03d8bcf0b7235fc0298d7504da02cc015846d09e909b612789d880a707d41c681491272573c0d38052849301ec0408bcf2e9e205c6ba83d32b9e0cc46bf4157819a32ac0408ce10f4201ec5d48e6f109e225403d8ba901023384124974f19ba055c3278ce284935bf433d4157ae9e205c66e83d326c20cc465a4121819a04dc09080b9055601ec0408d9306da08ec124826d0512055c3229037068a171c70583a682af4c64381826d04ea06bc12f807b01ce0c141868157144a501426a84c1013a04642a5428986da09b413a8249049a035c2ba83bf05121c642a3846307320a7403d8081016e06b4b938572877f15d41b6826d049a0e740408685077e4c641cc83550f620c34b5843bf86da09b4124823b0102191481b834500f6020450383a7ada25bf4047436d9b26))))) (q (q (q (ReplayFast.packedGroup 6 0x23410383af29ba53bca6787f7082a1b8c372862d0b9e175446e40d3800a040c1b18d5901a63cf40818117008e00a424e810d061a05f409f90810006371464b411786c6045a081c3631d9e034c79e83f9212200cc186830921763e6ca3288631006040c84088b526f252ac82091f705524adc09e83e682070d8c7679091006642e48e1908081a700141b180d30e163e6c1fc909126f247dc0818f9b150e52aa069c3631d9e034c0b1802908aa42dc0028f9b024e4274046957f040e10243fc87b507b653bca3880cb0f9e225a093c36307da2a0a08bc0051505034e06987db024e42d40d4908081a7001442f87ff06c63b3c7cd80d32afe0db2069d465212100a600283630052034c85d84a308fa2a0c01480d32176129c25181171e79034e014836301a600147cd835b094a3cf44ce83f91ab10d6e00280d3216619dc014836308fa2a0c85a83631d9e3e6c385909100624bf4450825f23ee42e4081c35b2465034e002880110c200a423e83631d9e3e6c018856501a60f1484840d38aca0d8c76780310ffe236440087dd0ff2220c8598677005211f42528f3d29fe42d2014d0b306c63b3c1b590bb0cee00147cd80310aca00a479e81030912034c3fc88010ffe220c3ee88d90b5e04ac81085052169034e0148f3d000a3e6c1b590bb06c626740698d5880530d8c76780051f3600a485b957f005242dc1b590bb21660d8c76787f9100221841b9955b21210dce44190b306d6001401483631ab23b3c7cd803121760c0c83790b51b6a522ca4e90a70e7e107c85c402986c600147cd836b217642cc1fc9091090a00a48fb9378805300141b590b321760fe484884851f361c2c13a94ab06e6020406692332f860afc0144373a1223e6ca558083150d06b60d68f0681a70fe4069436b86d642cc1868f3d090642d21b5c36306d60c3479e80051ab20fe408b436b86d60c3479e436ba1660ba4848836b06db0fe485b436b85d242440028f9b060a41bc33e83631d9e55fc3fc8883084242d46d690a686c70fec0c1800904f20b4c53f42e9a6f200147cd411787fe034c37f856b212242cc243811b1f364de412f91f72506022408b40d3823600140698569022f045c84040d3a17642cc1ff8ecf2122158c38580051f3619dc24381030b3a4de46c3923d24fe097c130807323ee0ba4941906f01a60204045832116990d7e85b88612122496c767435588fa40d4935806086a3377c0724145834a364c0a2816d861a01da0a2c0b90612109405b80411b2601ec04083a1080239ac1a8830d00c2033415f87c302da0f840a28b8886a310946c9808101720e8420083092e7202dc21184c5127605b48f8833b950234fa17bd69d0e91003633b800c85bf094c434403780720cea01ac037006a562a02cc05921890b46a2d852a858f097c3e18eb4856700d41588d9484ef226445f41ad835a09da155c36b135d0a862278d688523205c662421d8eba0872145c2f701c90a261b48195072d09c61a5800884db0e0c32d42538b9e21d4468840b09fa17e2016c02d29bd092e044866c847f1da416542318d8e5fb40a3823d2911002e2ab8267001508ae1e48e0a842f159433b979309b223a447888831006114c2304205ada208061478aba83cb005c52641c180625b6a0d7c0911b1d00a61548028826f04ec3b24117a1663cf49f38d992ded03de7c9907b1e6a272c84140eb813a5102060c4510f3601cc08b91ae8133179416d408f882621aa033c0170a19010e15f81370a8d000e05b81a5000500563a8875301820e52001c205061a2774ba593d32c6200540018009040a1ae435b86b10d56070405f8693016e005c9698305069a0ca403391f30eb603dc1d98e012da246242c782a12e5a1354235835f01fa023c0d7804315763b240998ed2811f108453b823e80cf0814182974b27a60054358800325a60d3419494492c62002435c86b70d56070405f8693016e005c3b787a701d64a0c033808f084201140568c1b005603f411f80092da237dc2e5809903ca0ac412c93e71e162b620f2d0872102099c56c4099829e3e8c7c98f911f323e847cd83b10aaa2b645b382390b42397c1b986c10fe9023e9418009002e068c0d780432da2027405d802b01fa024404c8259011e3e7c0998f94811f0ac484c808f12f5026684292c320f502467878f4505623cd2021c043033a2894bcb404380862e9a033c009002e510c12980672946118c13885ea800702dc0d28205060a512419787bd026a07fc0af86b90d62070400a80bf0d264b4c39981a303ca1e9cba589dd300202645b48003248637dc90b853d2f8645dc43b925d01d608040488f0f1f3e3e647d0848309b211fc6bd85a71af10246048822b056209647a28f0b042d08ae8438f3504ce085e081822a812301bc04882a084033e7484190c1215200c415894c083cb081418294490f7a04d40ff815f0d72070405f81a32c624f4c4ee820114d6000eb6881e303ca3e7484190c120e2000c82141e5ada208c40f28f0f1f263e1410b8f9084633d1484490772092085e2418351198107962b080911e663cd40018f268123040c04841e39f3e42f48639045210a0794839417982f206f20e0c015017e15dc1024015834e00520c8c0bb042d005610286b9002903de9e78a6a802b58c40e0832d040a02fc136823104be02dc96981a30512) (ReplayFast.packedGroup 6 0x4c600d813102aa0d0466841559572131c670413199e2006c0988123148222bc45b87e510aa4b546688243065632e2098c4c519c1044e2698cf08207099418f40dd8792020a062c649079210c456c97a9018a114459040c58c92031456c8451017e2bec4f88b270f3e005c05780bd262a2e949ce80dd08064cb444e88ab12f903763208dd5005623ec0cd811305e6503406786bb01c9031622889f1017e03142018b1b15f607bc3248ad908222c8458d8afb164e29c499688a310aa4c72062c4310792109a058c75d0416354c5b88d2309b6360a056d7c303b902a609a80a9016202b426a870b01fd02b605880a9026a135405b8345002e02b41f680b10e0602a4210853700820f2c08181a70eba1c2c062820b03d102b61a28135015a1c2c00b800905761002058c0b7017e04ea054c017036e037405880a9060e2b0206ec4c901b903fe07f866881bb02fc0db80410606084c4fa830903720694b68816f015a4ef4186801702aa079c098833d06560c0406e8369043a06748fb416f861202fc0db8303042627d40d296d1037206dc00b8041015a05540f38309017e04d40988ac10602017c0b793c7069a09740ce80288427010400b81b703721ad40f380ad02a908460098499151d081e9448912807300cc01c8e9883bf2a3429688a083af3a647648ed324823a2a0e7c03305a900060eb8000839b084416e40b1839e02c20e0c0390381007e00e801e831f084c23941878b7a0e8a0a5c65106ad02c60ef80b0825b005c1ac4117802e240201dd1d3095200ea07ac3ad01c903c620880f508ca16ac6e4941d07a21c3c21380bd2e71028603d8077069900b6436877b265d006608b802d194e00645f480a1194602045929445029502860168ca700322fa40788c53070a1e5455281f1049617dc3c5844b0412322c055812d01b2028462e80b306e22f4463a8c9f04c610442a486410cbd03c600c8be9005a329c55280f118ea063c6518277030e0df498b418f822e00645f480f118ea00b465387af0c2e081cc124117990200640168aa5194e576c5f440f1803200b45528ca717d203c4aed8c8081e300640168aa501e2317405c8b251bf6328c9de81cd13ce10c4afd88e310661432078c02d00324e74142402d851a00b40c78ca2805b01ec0168c53244e32041468ca300322fa40f8828325aa212c90285c726a2317431580f1059208ec1a695d72e120c9c36d865909bd03c62e3935118ba213c4188853244e32041c6807b17420a0492292912e1206141708c690632051c08b402d85060a342d48ca300322fa40f8802d09da4c94645844b09ba147c2f688b7103a215498f8c80805b0a0c1468ca300322fa40f882c1164a1e2c9128761115a22c464087e922f64e8c0788ba1038a4fdc64a86b900590b0614685a9194600645f481f112a2215498f922719010a0e00c8be9050632542848c75051a328c1608b25244a22dc42a82e90fda3202174c01917d20a0c64a850918ea0a3465182c1164a489445687e9030e4e8c9fb8ba085830a0c64a8c7500322fa403d922717424a94640428398ea27c4629828d1946279c1418c8105821d3c645844b13110b0600c8be9058a327a141cc7513e2314c1468ca300322fa44f387a900521e2c2258209191604b42a08c5d0506327a124c4510051081e0408b25089a465c64541bb8e4648c2071c7231021006617481bb194602045928207089a322c0718c8103fa02fc62995ff06b6214c39388b3193e13f400c420781c6320405f8c530006092465341bb816e063e3c580288297322c3d7820681c7038c1608ca281c70ba40a58c5d016e2c940fd8203017e314c4f380bb0e96322c32280e3105e0be40c781ba829702fc62985f7029602dc592435b83163252160c081164a1ebc160802885d3000c653428d8c261e9c4f3828d0eb50b06226820719150a166538c8117d20e0c552927884ef02e4592424b870a07c428585f7050a1da499a4237983606f2107c09d2ce5081e31c824b232d072eb9c954906b105fe2d987ac809b005c02641638f4a05fc16d41618d06290a093cd3d035e204c3a08fa32b5a426208fc7c32e16111a08bc2c10395042e12c908682071104026810b1829024e43584430d061a14151408d946e048c02d4029800a045c081825f00524244b9e82e8805300a485d81171e7a42d4182906f210204040d483f91f363cf4081825f216e156c1f680931ac100a608f810304be045c79e8f9b133a1fec3db87f90f6a159485a848f06c63b3c017802908aa388c093909d07f242dc046800b2b860f6ca7794cf0cea19cc37294710c5209da093c3ed023f045c79e90b5091e040c12f8236822f42d408f8005061a0c0c85d906f0cf202341f690910916045a08fc30907f21c34081c0d3018a0fe48488103216a122c18690ba820703141fc973d01a50316062800506c63b3c85b8f9b2afe20041f6835e818b040c069800501273cf485b8f9b0ab6083c1b18d591d9e427402883af005e00a422a8e232afe081c1db87f910021fec0f9811f02c21ed43e287b70f661054062809327b1040e18690bb02fa42dc0028f9b0ab60d8c01480d31d9e0c0c840906f2afe19e43ff88d9011a12e40818dc50d3d040e23e86e109a902361b18ecf216e3e6cabf87fb0f6e20043e287f90f6a156c018820f1ab200a422a8e23213a)) (q (ReplayFast.packedGroup 6 0x4ccc00b817f2c36090456f40d581421714002833f07fe1c2c06980750102167404485b30996133c03e835d03da30a4197822304ae08d40b282ab13020574acc8705195d034e2d985c500ea03540018005011201f4267817d065e095c1fc83ff00d2039403191d301a5035605480892e4617149df870b069a58a4002807d07e60fe42dd80290006020400b859d1576053c06a817f16ea023c07c81b1105a1a4c045826901c9035617880e5138e1ab416840d3824e3392068c08905c501d6002808900fa5c8c17180810c7619ac3d383f91d02035406892fb01a601d2068c1d901a20dbc14e807481ab02a4a0a40d1800a277410040758112005c03a80d081a71784069407581020f9ca79809d2dc6163c2e280171bee03540e480752ed65e9c073820f01ca53cc2c780170ad6118c3418427083a1ab4197979681cf45b407480e481ab0204008824f2a5e27149df834c80fb171404082a92da20354abb8df70c7653cc53382e300fa0c141b280e707ce0b3c0e496f903ce07fca9740e7ada20aa406a801701a303440bf407dada20aa406a8df72aee18ec040866b22da083c21383f300f90356b6880d38bd224ba068c5452aee37dc8ca81d9106501a605083050b8a020c052829f1a7601a49df833308fa06bc18981a916c901a614f80170b8a01a458e8539053205fc34186ad02d22e22034d74b13ba034c06883f300d1034e18285c50e020d344d0832881a3005c0c840a5814a059454e824103ae480c08081332482157c7d140a18caa020e2128065800e020a031c4cf0325017674484911d5100ee12f97c302f1009e379828e800f001c9138026800f009c3048619002e364c02e8077000a001c03d808128ae108c03184250042100401d8163069a289426a82b707c6118a01dc7230e3e38041aa92e708fd009e05b80b91b26017403b8005000e009c1e48401098a108c49d803b037a0cea01dc0b90102364c1e4800708021314b9c91f0804f364c0028007014234dc05c80071b2601742128401084601dc0028145004e0284073806500760afc3e1843280cb020429d86c92e7201ec2f6972f2c5a22f41bc84050032474c6498be3192e2e6c6488c4d0f3207acbdf403b817202040a286c900ba001c6c9857108025e1401d4027817202040038d9300ba109420080a100ee001409e814508464c8c013820923f60b1cb1a9405206a034c18b8dce804f01dc032828f1826009a050c0071b260284212840081430abc05c8d9300ba01dc0028007027a0ccc03291fb02810196a8a828f1315017602e8703002e1d443a9856f0c1201ec2e386b901a2135202ec56f000e364c0408017000a0c1418684310c425ce436481cb0bbe0dec05b86bd117a08ac3a684c5138e02ac93883eb2f12007406a80650342079c10481bd051e03da003c5691b2601ec0408017020601dc1a98113030e4b64919858d244e001c05083f900ba13541689405278e5a7421182d8822702046c9810300ee02e41d0410381021c04081811323ea0e84507887e8227040c3808081022602e411541138ad204f418285b7025a0cf413a81030e0200146c9808100ba382c05b847d051e0f82081c01701020e2c355829a81c71bfc43f91f4810f021c5d5813119ce07dc08986c501c633cc081943b19c1040e0b78cd101c633cc0988ce702261b140438bab02920cf41958c511972055400d81b30a1622bcaa087e51062040cbf6415582de33441958cb9000a038c67981130f36021c5d581f7124e065421d8ceb115e13f448940e382aa33840b78cd101c633ac0898087175604c467381890b3a0f243cd81f7063622bc4c28003003506260aa8ce102de33440718ceb02261e6c0988ce70d8a021c5d581f729d60ee4aa0955302360f4c27f801b079202dc4ee8083033a58c4223416f82261e6c0438bab03ee04c467392d5109e0f2447b831b0b3a5d7a071c15501c633820aac1130dc2021c098847d09a9044e6788341022633440988ce7010e2eac0a480b716665d641a28c508227006c5dc8509099a3382043c4cf19c201ec59981fb022633ccaf188b710aa021c00d8155198606ac0b78cd082ab021c00d84cf19c201ec59981fb0262339c0898cf32bc622ac44e88af112a05540ce84d319e21b140c797a319d5021e2678ce100f62ccc0fd8131022633ccaf18155033a021c675841126ba5e94661411380f605540ce84cf0262005c001801b010e33ac2089329283e105ca8486410df61a0c1e68083113d021e2678ce100f605540ce8b33089a07ec08981890262339c22b850914821b1444989ad115e22ac1e98895240a227440b84b509ce021c65681c7102a08fa0aac1550cf633420aac15502de006a0c7c4570a0e1a520b7c34b19e204d42678ce10262339c78b980d198606544498cea82ab055467984cf19c24e8c9a28cd082ab133c670813119ce4afc45788f702aa33c4362961c82ab4afc45b885525da0d2c668411182222b5a098c13109962eaa098c19b02aa06742628ce1026205bc28384fb19e64e24675416f831e555c0b7418f833605540ce83dd012a2ccc0af84c919e207dc0988a0b18a201cc00480031d7233cc2628ce12876141c34d83f70ece1b043618aa70b4a063a0cdc1551666132467881f72b2622c48bd819b18a201cca1491ae83371324678898702df0cf46684155816e) (q (ReplayFast.packedGroup 6 0xc1435c80050026025c8fa4013800a0fcc251849b094e11f41ff858f014a004c14f40a58b1e001424d84a7094611f41ff82bd2da2078c0528177062501d64e384d51c1a09f2015c08301020fcc6c9807b0dfe15ac182830d002e0fe4059802b23ea162494197c3084e162cbc880ab083a323c1a682091322271c03a40139e6a3bbc01a801315360544a5583c10abe3e1c7d380f51ef1004eb768a8f00260ab410883c10abe3e1c07acfb71f6221642e8867d039901d62d89635280a263a015cd93061a02dc00280b307f2005c182808307e601ec37f856b0d26167412f80b904ea0cf4b1a940501565a0c015811905f6271c24d83bd24a227d4b4096d100362afc92a81ad0a1201d2061c5690eb902d619580f4805b1324bd24007816a00b40038bcf067e59e2003c007018601240938d4f16da01cc0af812d016a360408f8d7f005a30bc0a28693183904b60618049000e34840968bcf024e0cac6a7412d865e348205ac11f025a4e8c6a780b50cf504b608f80c30092001c5e781271a9e0cac69081550186012425b8d7e823f047c1a08d4e823f001c0618049024e134c5e740c3868a0d0c19e80c31a9d00b60148007000636040aa8d4f05ae047c5e7802d1aea04c4aab402d800e0b5c0aa8d4f000636040a4802d1272046caab84fd13ba05046bc402d800e2db43f087e5112222bc016812c823f047c19f8d4e823f04d40ff800302b6000c6c08007026a07fc16b815d1af2047ca158d38823f13f40038b6d023e214c0d5415d88224d9c04182b482b7056cbd88d7882b736040038b6d03f651dc45b8855074a02fc670415582aa0d24024800716da0d2c5e7807304e20b5c19a8d2118e201b402f820c82ab0cfc5e78d7f000e2db419e82d700920cac63880731a4208c40364145979e35fc0d988af06561f94690883704860b84152413189fa04c2061cbcf000e2db40fc8d7f1c9e214c459959302d6555c16b8d75018604c6bd58d78818713f4061412d81ee35e205ac003185e04b427f80b4825b4e8c6a7955527464b546a7411f91664a9a05ac0b51af1030e08e811f1b0102d600382d71afe02d4265841126ce22546ba96bf2a1102d66bf879b115e001c5b680b50822592c6b240b59afe22bc0038b6d03f6030c5e7959305ae1114bd5806d1aea03240a480b4818754243918d7f0f3622bc0038b6d2c963594265941f02c23c8a05ad30d2646061469c838f0f9500b6457800716da07ec993841100da0e4c06487cb030a4ca46c0897d185e00b4bd5936716a635d2003c00700f62f3c6a781f5018635e405a8d810f46000c61789851ca622da05acd4f025a030c6bc981b016a30ba061c1452cf204b403d8bcf1a9e1accb998d7f0d26030c0984145816a04b2098c1311ae904b605b812c82831044016412d810e01ec5e78d4f03ea30bc0968d812bfe214c459897c825b353c0438c2f06fe05040668723284a512c425920502863594b358d39026204b20a1c5c704c505060438d4f1af202dc1628c2e825b033415f81970e35001e10480071b2603ec0964131816e050461781312cf1050605b8c2f2f56359400381bb1b02033415f80b9010e4f8c4108d38827b03ec0434131800e13246bf81311a725e9c182875c8263353c3d181ef06ea347c9da916f1af2212c90297ab1aca0b5c066966b025b02e4670412796da01cc3d18731038e5d6208fc003185d04564c58abe82273c3c1338f4282072bec2858b2681f30a04a8a40dd8476048206acc7100bf095402f811e81a3005c0bf406587f20192024c0dd009231fc068818b1925012606e8049164603545cf81f301a2324c1a080190656566463340dfacba0d0400c40dd81ba31fc652800301be2f9a06ec341003232940018be701a2324c28480d5173e048c2c8814709c103560688c9301f2327427d8049164607ec19f8c7f01aa3294269801912261a6c45788f70eda0cbc63340d581ba035207cc0dd0f7a2f9a06ec0dd194a4e8c63f80df81a22ae464940dd92fa22dc42a833f25da31fa068c0df01ba31fc26680190092034459140dd899a00640698ca50f2a012459181fb067e2e7c195800518ce050c21d80dd115e327407bc4fd151503760248ad901ba039e1e497a881bf133c5cf40d387920194b9440d1898a05ac64c404981a632943ca8049016e2f9c0f580d118fe0d0400c81b3115e0cac002843b18cd03560018be681a703449138c7e81a302dc5f380d12bba3292068c0d119261ae4003875c81a3555c28480b717cd02c6b798ed481435f14a59948f1ec9025e15e806881130014040801700d2022415e829502fe471c9d080d100a618ec53394f30b8a16741fc83f3011625c404b80d301420b3cb7c81750302109c2578115017a0c3c8e982930161028615e97230142109a069c3f3008205f44a78e6b05a102868ca80df002e12bc05e84f508e21c5a04bc0bf00d1014e0348617000a01a405f8069014253cc31d83050102005c2d980d30f5e0af4186829502fe1ab4341876f012e1a4c154859d01aa0abc029816918d903568428b01048e07ec03a40d381d200147e6407d85fa08ca03ac2070dd501a606980750b8a001404083ff01aa0284044807d13420fe409b952f26662aec034808b0b8a0204a97933307e60ffc385800509aa0d7407381d50f5e0d34147815b0ab1039e2e280812a5e) (ReplayFast.packedGroup 6 0x9e6c9816d0035008601080b90842364c00d94052c6a005c0328077010601ec040870309460fb418284d523be00ac9869251026e5c9c8429719000d00860028d93003601d4a029635015602cc0328077027e08640108305023100866c9801b00ee0194381807b01c5006e03d801b009e00141a680211b26501402f8027037a026419087c3027e292c05c842123be103c09b40278172013c04097c3001e01ec00d83f900be364ca028017000a0d3404195772da22aec030802705de0bb42e38137003e265a030c05f1b26501400d8083081e1d74147405f9b26501400b807b0036013c002834d057e017c190824f015a5e9c41980db0176003c1fc96f911f649ac03080cc817701ec00d804f069a017c19080ad120a005c1288d93280a20cc23197a724a2020c00280212b4e0abc69b40ad80f6006c027834d00be001401080bb015a026405c9427026d02b61908d932c6a005c040800f018602b205dc07b0036013c1a6805f064a001401080831b2602043d880b9051e04c44c596d107f22aea04ccd931315017e06b8d93280a58d403d801b009e0d3456180b92af1014e0418fa3213203f4863404f817200843818331000a020c6c9804f0386144c082404f80360084027828f0662001404180291b2602640de8f8112da45dc02f874100a6194c225825919b502666c994051066005c38386f70e5a20fc04c836e809f00146c9870b1315006e0028d93041247ec02794050712008400d8240809f006c01080051b2634da00dcd930412489c9a18d930412020c04080b9027a02e46c982090106013c07d801a809f00a42258d930412020c28580fb19b5008605c81410052020402480b900423dcc0278dbb01760f246e78509210902ee0148081009202e40108f73009e001455f404f889604ba010c04f0042050c2e38109000a020c05d80d9061a1d7206ccd9300f640d40b4800f0d62289205dcc9117c613fc01e404f81a6008603d968101720084040804900522fac62a8c830586112c16292d5191a3284429804f116604b2010c73300420ccc05d8081009200a400b80d90a1636ea06cc083010203c41e797a8809f020c0734021810600a46c9808101b20274027820923f602e43f796710042049a027c0b9009e020402485f72ab1013e04080490052036403d96810e662c74225809d0f26020caab8bdf189231e45e8804f0eea104463e40d9817203640a0c20901020124014844b0106364cb1a940501f60c5c62540d9810200a405c800501060364b688f7281b31ccc040804901722c74002808300f603642379557172e2f7c624967d024617dc189413f9b26100209bc029010209ba099c0870896336a098cdf70bca29aa05dc0bb031a3282097cdbb06fe31e2096c3330a35049e07d8f728057128c2ba849f1c1a00aa07ec083024e433ca32885f11b2159c002820b211211d481081a9026619c486088a501fa135c23c84c51a49049ea3288630fbe4de412f8567295600140418305001e06bc085897b024e0ac44968132824f41a476381010012057cac3411f81521d9207cc0f90595045e84c8741213504467d08f771f463e5432997da82131084010410785be386a012c491004903a600781bc80bf205c02f405d80ba03a413082d31d9103a602e826104760b4c97a8d8880bb0b4c02e823b24323e94169805d04761244901405d80ba3a7203ac07504fd038e24d8a2481c32c2409740bb89ae063427f8bea814f04fcb45810709a902962aa918d037d011e02384a1017e5a2a04fc561045901f60b8813680eb364c032c00f00ed014e0408087187e0dfc6ae4035838208b200ac3f301290046471834c801f15ac37f8017001e0fcc00a91bf006a1aac3568343002202ec03a4011801e0cf41a180530ad6005c1f98015006a1aac34286810a8a205c2db83f900ca1bfc008807d012a524c102407d817a0ce415e40118d5a1aac8df8017002201d2029c27b001d00d6047821a8057103426a4015802a003c2e2802b0dfe1a4c2ce802916ce0d0c11c814f1059005619e800e802700d4788400f801e1a0c37f849b0ad6271c1f983f90026005c00a886b0522104417b40158ad61bfc00789c70056005c00a83f900261a4c2ce809d0caa1624be1842727a60292007c3f307f2004c01586ff0ad61a4c2ce805323ea162420d97c30b1601f421380a7013e038c05e80a5084e005c40b841102220a4407082e70e4a003a071c05307f201f400983f3084e027c8fa86ff2f8615ac941841b0b12005c43f84a7017a0c1407182a30221038e053841d17ba045c53397ba813f02544e9407d8dfe5f0c00b80150862219a029c0170dfe16cc029801508620424331860701d1014e03e85450d0a0fcc1fc8013084e014c20882910c720b9c4d8405380a62f7203ec5b307f2004c2b58a20802701f400980e3000a025a03ec0170dfe005403e858b134247d203ec01700fa047c01580170dfe00542b586930b3a1624be18427013e029420880290056005c37f801500061ccc1ff8969210a42548639045061a0c2cb6980372b010296001841d132200a45b38a37014a08e208fc017023e01f62d9807c823f000c01580170dfe00540098427013e047cbc580292da2308a08fc0170dfe005407ac005057902960f8882c812f020c04b40138d5a005c37f8013002a10c456897dc8027)))) (q (q (ReplayFast.packedGroup 6 0x6120bcc011058505de008817882db0044942414d802205b209cc01119fd04ce0088bb2824b00446a3411f8022344206cc01101b104360088c1e81ff004468e40b18022356a054c0111aad02960088d1280f7004403d4077802201da04ac011180d023e0088bc280fb00446aa405380222f52026c0111ab901160088d1480471a1c7cb401b8022020c1058513084200a4002804500460fb41e4801b00a605dc0cd96d1009a04ca029c01113ba29dc0c740238022020c00282bd0416144c2108029008a0fb41e5818f009a023c40b8dd50045014604180478ca600ba020c011182211440c84033800a00441f9804107f2020c014802f02760aa4007875d0416063c21480311d323e547cb80332b1e4884028852923710106008802907e6020c1fc800f008201f400180311f3e082c7d28f95008e122cb68800701c602541504041855200a41f9808307f2003c0208047805e3a647d28f951f2e06e4019922100a2246c42c885d0a521ed446883d90a46113c3ae8f9f0916038a020c2a9029a00bc2b082a900a605ec004825f044e1fec3db83f5005252f48468d7707fe425a018c0830062011c02984210081011e10f83fb05a6116409c8083006200bc0948abf005206dc3a0865311cd00c6186803108b21064866901307f65c3484d403181060c34536802f1db204a4018822d10021ff443088d1024a1084858820b2321010602983f9043e00bc014812900823b4c69b90c5044a42aa020c011005e1cfc014805307f201042ae8693014a02c400380871b7a05f402340a5806208b4a6087fb215a1edc13386530149027e158907a80a700bc02990951d92010483d91c50ffe2364bc99093003604340be84f280a700bc2ae80530916027c10f8039045a200443088ed1da5027e01782b12109014e09494aa808311f4252849d0082014c73b813a80a700bc2ae8ec9212a424c018873f0cee1a8c47888030252027a020c49d094a11f4017855d02f6002412f9379212a424c39f86770d4623c4401813b0552089a017c0531f46010476b802f02f6002412f83fb01fd014e184802e80830014029806b1f023e8c01780410376129421090c7215e05f418680a902525a2c86790c1023e42220ddc0ff1f45014e01783091f460fe484c803300a611f41e08863100652cc094c0a900df010418482a902ee5b42029c00507f24264019800f219e158c1e1886310063e8c0179781003500be017806f2196003c7a280050252014a037c02f213200147d181bb1e16368a017c00503763e8c1fc8f8100de432c7a28ed7005e22a43fc88010ff600a43da87c50f6e366c1f690a28377060c1fd800904f23e8c12f80ff9b464262008c01101fd06e67d18f930e823e920abc58502ad06de12f8279124506ce0048ec6803f02642268451182e007c60f41b18d6205c6041875c81e703cc010401b803604d40b8408f8a6a023a067c0052df1008e01180ce830f098418a411f8902085a047c545011d029e053800101fd029e09a80e500c6133c1a1832f000a000401480a723a604140c640a788420c8c0534001868e0004008c083002100061a180050006003c09a81a302be1ec408f80010306133c1fc80291d2640d40c681e11539047e1a1832f001e04d426783f9005231c481a818880030d0c19781ff00020da414481d912c1040e228981910f903ce22b806481a3114407940a7831208dc0c640a3922e071428b409788a2036a01bc0371e85022eb23917e8113564c45788f710621e6c0a395d3010a0a9c21b40698e161c0c4b64067902e061a01fc127000604c200fc0ff00d203fc007801f0b7603441f9808e803f18e400f803f017a0a2c0f2403f810600fc07f4011801e00441fc85bb0b6600fc0448069000a0cbc07282bd01460cdc2134011801e0fe42dd85b3007e004400280e52c26022403480970532535c2134011800a16ec01f800f01ca004431a8067012e0bd431d94e480231c2c2e2801107f2003c04583f305a100fe00783f901160fcc2e0817d015201044d080a6806f00fc0144013806e0704009401b8036047a046c01b0119031600d810280fb006c03e40938036031200bc0170125023e00b808e835f005c3a741ad8036083a075c01b01d506ae00d8764834f005c560413b803604ea0d2c01b2ce5053e00d814e833b006c11c405b8036016a0cdc01b1559065e00d8a0c832b006c59a4193803654ba0c8c01b1601063e00d81e8831b006c663418b803628da0c4c01b05ad061e00d8ad8830b006c0ce417f802e1c520bcc01b16cd05de00d866e82df006c578416d80362bd20b5c01b126d058e00d893282c3006c589415d80362c520adc01b162d055600d8afa82a3006c58d414580362b920a1c01b1659050600d8b50827f006c58c413d80362baa09bc01b168104c600d8afe825f006c594412d80362ce2093c01b168d046600d8b3a8213006c59e40fd80362d5a07dc01b15f103c600d8b1e81c7006c5b840db80362d6206cc01b16bd035e00d8ae2819b006c57340c380362d1205dc01b15d102e600d8af6816f006c59340b380362d3a056c01b16f902ae00d8b4a8133006c581408180362b8203dc01b16f501de00d8b4280eb006c576406580362d6a030c01b16c1017e00d8b72809f006c5b1402b80362c82013c01b15e500865ae801b816e009c00d833d0041) (q (ReplayFast.packedGroup 6 0x156024824902a101462288d01175e03040448c59007b0cb467b4027804e01d402c9556804f00540a28057007a009c0b7805101f6053402f819700b604f49ce832b019a02ec1c9862b0682015405c405b80a203ec01e80270e22017c040819706fa5ad4034405180be02040a681b101722904457833d11ee035c028832b0175016601e802700be13fc0404057802a051402c805701f6017c0cb814d002a051402c939d019a18ac1c9803d004e0d0405c832b00aa02ea02cc13d00b203ec00a805f01020df40a28083007a009c07a82812675016600a89f1028900f602c807b00e203ec02f808100b61044320803d06fa04f4a8a881f2f4e1cac05e8296807b020c03d805b029a039c0b7805f010201c407d850b03e201bc0668393010a02e4af1869b2d6a22bc45590e70ece00f2042c34100e203ec02f80812bba01d203dc06f00e203ec03d814d00be02040cb807f027a1cbc0cf836f05024afc4559205103e02ec19e814d019a18ac06b823d059101fe95f88ad11b61fa445588390a161c4c1be8361018e0a9c91d407b80be0204136807480e31c8cb4f807100f601d402f93450101011e041804680e3020c02d8047835e507c023406f80de03ec038807b93e205ba038c06f01f61c8cb4f80750106279405c805f0102142452088ad0fd23a146ec813c80df01bc993805a80df017c040826d00ea017c040939d304a04f2034c3410171017e00a80bf0289016600a814480af1c94b4f40558d8e0ae2029d3b30d8e0e4491288ad11b622bc47b88310fca22ac3cf95d32fda1464042954f0cf2040403885a3048a202440387dd11b220a409586a305d6052ca4840518d8e138a023c4112652227ca8481992f56540201ec8f70ca619344ae4031802a011c0434025802a021a011c183001200a400a827904e60b4c04183f507f60ffc0178023036e194c6bb88cb118e200c46880250a4609ac18680310371009635780150452044200bc3f907f600da00ac083004a005c004825f005e01fc15480052da203ac01e85f7002a014400784390216015c1fa826b0052055c08889bd013d014600296d1013a069a01ec0052da2027400b82a9004a0024075807f034e001401280170012097c017803d05620fec55f403d800a009400b800904be00bc01e842107e20ff47cc80291f2e119c085403d804a001400b800904be0054135800f087201a2012c059002b00a415480052da2014401280eb002e00f40c68015006d00961548051000a5b44075809d034a064c03780ad012211f4059802f03721d04763907b022a4de40b28025039241a2028c20b000a01bc05696d1055227740288f17040637dc2a280b480a3014400b803d009a09240274051805e005c01e805100aa0884029405180de005c01e80d300f6014432784c500bd034e03780ad00360014135847d016600bc110955703be034c7ca40ad855204ea037c129003600bc00b803d00de001c2fb80ac81a700bc00b82b120f64de412f8073036502ce017800521160ac47d240ad81c60924003406f800a02440178c0b05624b42034c1110051015e1fd8058802f001402b8183002d015e1fc8057000a003c01480832da20aa400a84cb099e05f453980e480af04d4041806e80670ffc019405581f617dc0a6403d800a00f404180030552015201ec00500060aa40cd8193010600f40bf8426807b05c400182a901a606ac0cd8083005e00f40b4800f2a02015c25580690562294a01ec17100060aa406981ab010600bc00385f5012200f40078305022a0b940ac81731a6d00f604182a90006034c0d58091007a02b408a81a917c6001c017810b0ca6000c19e8688815b003c0b8408d92da054a034cf9f04d63c3c7ca8e991f423e5c2468eff078d0166007803680ab06b4b684051800602b4001807b0682013c1a28b8d000a0cc405b80b3028e13340719557063a123c0344039810e11440974037800a005e0288029010600bc00b8f951f42194c01c922110b61edc01b839b137a14842c0857f00aa1a4c0dc40558f223744041802f0dd223d445d87391f2500de01b80510052020c01780171f2a3a647d08653039e3ddc2cc803924422164412825f020a483c3e1831105ca5ddc7ce84b924223e7c0ef8fa500d2126c10a818109a9014600b8083005e00c4009805100aa0ac408a4055810600bc01486530d5e08b440087fb10c21edc910815928a214a45014051802e00c40098083005e425c91088631006015484340378802005e1f6802900360704041802f002e3e847cb842100a215547cf8f990856041a00bc02900360c34041802f002e194c01b842100b242b41599086802f020c017856107da00a400d81c1061a108400b8f3b1e863d0479c81130856094c46394ce802f00a400d83cd0aea0fb41868421002e0f24003870303821a4c041802f011a271c0bb848321520acc84141779a6e431484f908505620ea2046c003011a06240bb8343067e07c4024819104ce20b20e0c30d010600bc74c8e8b08423b4c76682b31d8d05ee024845102a9019e0bd802880230044033408d802202320dfc0111391001e008800680930044024403b802200ea043c011010d06ee00885a8833b004423f41918022067202dc01100b5063e0088696831b00440c7418b802206320c4c01103150616008841a82fb00440c4417b8022) (ReplayFast.packedGroup 6 0x1ffc423800b08fa302c8e983510006260ca5a834f00720e7419f838700021d044b640398d1e018c0018001069a076c0de85931c81000e19783210005002e00a8023043e52ac4dd808d02b23cdc84b800b02be000201bc083060a0c0c12f9035002a0092019c0231df60984816402d804634b2015c001002a133c031809a804f48840174025a6f2087c017909b126a204a00cd08d2a1a4012001c1bd0003000419580010682009c00c8025000602fc0194025805a009c0008015009211440158341004a3112015c32b00010096044801880134e7400440038006009405b804908a200040138341003202241958c6a804b068c01381f70002000c0248025018a00b401b807f027e4e7400483930c563614980803900560cac0ad8089099a006201cc0490be617bc95f88ab02d6058c3c9873911760cac2c0815b01121b2c45c4037804e009401680490002024c078832b01be056a015c049004e0094016800101e2048c00181a3018a07dc3c99287115a1fa4063813f273a002431588ab240a0a1c6f081c501f200aa016c01502c1009612480488003009c0018025000207d402496cf10a622cc1108001009207d43d08015016e03140b091cf0a3a024c07840258092005405f824902c1000e001802500020124016822102a900b60008015009208840168160804b009c041972906820cac00c8033068206ec1958049004a11440c5963902b500961a0801906560224631802502b500ce0bd808917b500b64f88ab901e1009e0248249004d0096284812301450026004802d068600cc0128036806700241a2802c804b009401c803300a204e2012c67b007211440198139004a000c04a8ab9009900de0198039006e340c11080448073030c01b8127000604c40f880770f3200240168015025e08bc196812d13e201b452088af08760d0c0134037806e00e400a812e807300dc01981192bba02fc0984037807200dc1248094806f00cc01b95dd027100de019935b0a1611448848037099e014201bd2251a0222cc22881fb0f2a1ccc004802d2c060384ba687390c964fbc01e403380120cf4016400984be00cc19f8033006e020c016834101ea00243d4804f015e53949d8967f00760b6a004c02d0012011c0048037005a02fc01f850b00d6020c002801b001e34da00dc0150372006ca5e81171575013e0198083005a1ea4b1d94df0e4a03b40744047824e01cc5da403f826201cc5c1400980660cfc01c8009007e007c7458ec703523b4a01fc033005a02540988b8301820d046044039817e00de00a8087049204ba019c037006613340364033806e000401992d510a622cc01c8ab9026100e600184d3024e473c0134033849200ca01bc033000200b401b80390492030a01cc1fd0b4e0fdc1108ab9007d00de036800100661e840418015005a478442988b3006e12540148451007202fc084813101ce047409b4037800208840614033800201dc0fc8033014a4b5442988b3006e011c267806c808f578c52080450006025201bc02d00ee00043d18015001204cc0398497000a00dc08d83f9001e40d44dd403380021e8c03b81f9005a134c2648133023e01cc55e402d82ba01242288033000224240238c5f00062f640168509009b27c40364047806600040ae804908a200b413680bf17b100ce019806d0106011cb948c5e808f00cc03684cd0032011c5ec815d00921144285832b18ae014c02640338066013619f8b90806700cc0ae804717b21424024879f08a2048c0fd851d115e1f941214047817e00b2019c32b18ad00b600a8c428043061c024401f8066001e0118036800300040d8802902f200b41da8007059a146c455889d0002007c0238451009e0084b5c84c901e6133404b4047805a007c0bc83b5000e0b3428d88ab113a000402680a92d721324266816c805b001c0008055002a00a401681fb08a2134c02680a9011e03dc03988af0fca1324998807c805b02fc0a14007802a00b40038056805b0154016804d009e016408180cb264e3522016c02d000f0004003805500e600a42288046805b142c0f8897d115a1fa46f48141000200a42668191082200b202cc179009a013c681975308a22ef2003c17900b25544003805b264e049202dc0592ea61144458917b01dd001e02c800700be043402d8c0280bf016400a80bf010e2514654405b8192034202cc007002a015e0a180bf0131001e003804f12fa00540a1817900ae4c9c0c8804f304a3a140a0405791622384455920501b2015408c8057032203f48f680dd25ed015e45787e501b207c4000808301ce1324014809700ca015c1a38026800f07c400080830052064422880e7009a001c26495e300fa22bc3f28057008f0d1c047400180520004023810d01621e6c06c81fb002a021c0c8808300aa0164047807327aa001c26280e713e201f40c7873c80b30164267800680b3015452088af11ee0cbc07f849301aa0482023c001002a02fc043400180aa114403085a7002a050c0c88001029e009c0238097017e27c40ca95410d8a1314032404787ee013c023802109f6550448987670d8a1b1c455800300ca02ac44e809907ba516c22a94128003015422880610b4e00540a1879f03220cbc05580d50d8e016c06d8059013200040de405b817e27c404c804f2a7a25f202cd53d1481015e0a4812302cd))) (q (ReplayFast.packedGroup 4 0xe0018fa08047000c7ca402180063c3a00ec0031f4900660018f9c802f000c02e8f0c8023000c7c9400b867a0cfc0004003803e000c003800f01c9000e00b80030106005410f801107e6205c0058d4100cd002e00c80110016097c385818500460c0c00a8305043e020c259803510022184a5a82ff23a60074a3281c915390066008800b00060fcc40b8305002a0c8401640118046002c00a821f13d5002e001800b00320fcc0084019860a020c001800b04ea0c0c1f982bf043e008c00980150966089c3fc880510022184013801880170094000815f002a000c011821f003e004c05088010f8a020c197833f060a060405380212fa203d46a0800b12d60b3ca5a920f02ea096c08781a1009606d426780791d1e0672010c305003e00aa005c02500020c14011832f0106005400f80a10ff2201400182bf043e3504a5a8021060a007c00540258006008c10f827f01060c14126857b004a0bd451a8043053a2eb49d740258006087c01183050606020c6b68015296a474c012402d8106008c10f94bd005a0eac01480330e821d740c64011802200a2010cf2106ce09147474003806e008c1818083043e0c142598015006a200443080130006022c1f98029004e2a74764908d00424012001c037010600bc0118303043e0c142598015006a) (q (ReplayFast.packedGroup 3 0x1400a801f004200a4018800307f2003c011826b003a4884248885f10ba07440084001800e0024000833f03a500260008341000e0fe4002801f00260004005800f0012005c21884b3153a0f1442e88d110be2364154802f003a130c0084009801e0394002833d004a06fc00494728003001c1ff801f017e0004003843101ea16fc2db827b001e0fe419680e510460084011801d0036003400c4001800e003c1fc8431000a000437080210046007400d86a48003001c1fc8431001e001425982a907e603d40138001069a033caf0801723ee0a440be89f100822aea013c0e502be018c00c80212cae008a012c2bf0115) (ReplayFast.packedGroup 0 0x8083005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37031 : (runProg 6 (evenMask 217) (s37031,get4 s37031 0) p37031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h70 h88 h90 h92 h94 h100 h102 h104 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R (R Z7307 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4290,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5087,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2778 u38 38),Z6292,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u100 Z180 100),Z3691,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u100 Z180 100)⟩,⟨Z1023,Z4522,Z1023,Z1023⟩,⟨Z2142,Z5266,Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6668,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R (R Z7708 u94 94) u110 110),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4756,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2354,Z5462,Z2354,Z2354⟩,⟨(R u92 Z3112 92),(R Z6866 u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4096,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨Z1515,Z4905,Z1515,Z1515⟩,⟨(R u49 Z2596 49),Z5851,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3257 127),Z7186,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R Z7350 u94 94),(R u65 Z27 65)⟩,⟨Z876,Z4326,Z876,Z876⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5146,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2801,(R (R Z6372 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R (R Z7536 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1071,Z4623,Z1071,Z1071⟩,⟨Z2171,Z5306,Z2171,Z2171⟩,⟨(R Z2989 u26 26),Z6756,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z470,Z3915,(R Z7741 u104 104),Z470⟩,⟨(R u92 Z1369 92),Z4779,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2509 49),Z5635,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3152 127),Z7058,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4138,Z669,Z669⟩,⟨(R (R Z1628 u24 24) u28 28),Z4935,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2656,(R Z5988 u94 94),Z2656,Z2656⟩,⟨(R u63 Z3273 63),(R (R Z7212 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3595,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z4368,Z926,Z926⟩,⟨(R Z2024 u104 104),Z5192,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),Z6448,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z294 70),Z3774,(R (R Z7555 u24 24) u88 88),(R u70 Z294 70)⟩,⟨Z1141,Z4668,Z1141,Z1141⟩,⟨(R u108 Z2224 108),Z5356,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3019 63),(R Z6786 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,Z3992,(R Z7776 u104 104),Z512⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4808,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2532 113),Z5707,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3195,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z728 15),Z4184,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5005,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2690 100),(R (R Z6114 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3351,Z7248,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z7475 u110 110),(R u65 Z127 65)⟩,⟨Z973,Z4470,Z973,Z973⟩,⟨Z2108,Z5235,Z2108,Z2108⟩,⟨Z2886,Z6580,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z344 79),Z3829,Z7596,(R u79 Z344 79)⟩,⟨Z1235,Z4733,Z1235,Z1235⟩,⟨Z2313,Z5400,Z2313,Z2313⟩,⟨Z3071,Z6816,Z3071,Z3071⟩⟩,⟨⟨Z567,Z4046,(R Z7850 u110 110),Z567⟩,⟨Z1470,Z4857,Z1470,Z1470⟩,⟨(R u49 Z2548 49),Z5817,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3233 63),(R Z7130 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4236,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1798 100),Z5065,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2733 113),(R Z6208 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3432,(R Z7275 u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z792 79),Z4302,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1887,Z5100,Z1887,Z1887⟩,⟨(R u102 Z2787 102),Z6312,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u100 Z187 100),Z3704,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u100 Z187 100)⟩,⟨Z1031,Z4527,Z1031,Z1031⟩,⟨Z2146,Z5289,Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6731,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R (R (R Z7714 u94 94) u104 104) u110 110),(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z4762,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u48 Z2361 48),Z5489,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z6880 u110 110),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4110,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1523 u26 26),Z4914,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2621 113),Z5867,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3261 127),Z7192,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,Z7356,(R u65 Z32 65)⟩,⟨Z887,Z4341,Z887,Z887⟩,⟨Z1977,Z5169,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R (R Z6380 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z275 70),Z3756,(R (R Z7540 u24 24) u88 88),(R u70 Z275 70)⟩,⟨Z1076,Z4632,Z1076,Z1076⟩,⟨(R Z2187 u110 110),Z5316,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u90 Z2995 90),Z6763,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z483 u26 26),Z3970,(R Z7748 u104 104),(R Z483 u26 26)⟩,⟨Z1393,Z4784,Z1393,Z1393⟩,⟨(R u49 Z2514 49),Z5651,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3163 127),Z7072,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4146,Z690,Z690⟩,⟨(R (R Z1656 u88 88) u94 94),Z4945,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2670 u36 36),Z5996,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3294 127),Z7217,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R (R Z7409 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z948,Z4428,Z948,Z948⟩,⟨Z2029,Z5197,Z2029,Z2029⟩,⟨Z2859,(R Z6528 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3799,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u15 Z308 15)⟩,⟨(R Z1151 u24 24),Z4688,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5365,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3030 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4004,(R Z7793 u110 110),(R u15 Z519 15)⟩,⟨(R u92 Z1438 92),Z4826,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2536 113),Z5731,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3199,Z7097,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z738 15),Z4194,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5033,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2695,Z6148,Z2695,Z2695⟩,⟨Z3363,(R Z7253 u110 110),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z139,Z3645,(R (R (R Z7490 u24 24) u88 88) u94 94),Z139⟩,⟨(R (R Z991 u24 24) u28 28),Z4486,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z2119,Z5245,Z2119,Z2119⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6616 u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z360,Z3842,(R Z7628 u110 110),Z360⟩,⟨(R Z1259 u26 26),Z4738,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2318 u47 47),Z5407,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6833 u94 94),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4056,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1494 u94 94),Z4882,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2568 113),Z5822,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3238 63),(R (R Z7154 u104 104) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,Z4248,Z758,Z758⟩,⟨Z1808,Z5071,Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3452,(R Z7287 u110 110),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R (R Z7318 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4308,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),Z5135,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2791 102),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3716,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u1 Z211 1)⟩,⟨Z1051,Z4534,Z1051,Z1051⟩,⟨Z2156,Z5293,Z2156,Z2156⟩,⟨Z2961,Z6742,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R Z7722 u94 94),(R u65 Z447 65)⟩,⟨Z1341,Z4767,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5496,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3127 63),Z7043,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4118,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4922,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z5918,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3265 63),(R (R Z7202 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7380 u104 104),(R u1 Z38 1)⟩,⟨(R u90 Z904 90),Z4348,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1987,Z5176,Z1987,Z1987⟩,⟨(R u63 Z2826 63),(R (R Z6392 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z284 70),Z3761,(R (R Z7545 u24 24) u88 88),(R u70 Z284 70)⟩,⟨Z1094,Z4646,Z1094,Z1094⟩,⟨(R (R Z2210 u44 44) u47 47),Z5341,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u90 Z3004 90),(R Z6768 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z491 90),Z3980,Z7756,(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4792,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2524 49),Z5661,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3175,Z7081,Z3175,Z3175⟩⟩,⟨⟨(R Z695 u6 6),Z4162,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4959,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,(R Z6004 u104 104),Z2678,Z2678⟩,⟨(R Z3316 u112 112),(R Z7239 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z7417,(R u1 Z92 1)⟩,⟨Z961,Z4448,Z961,Z961⟩,⟨(R u48 Z2050 48),Z5205,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2870,Z6540,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R Z7578 u94 94),(R u15 Z320 15)⟩,⟨Z1168,Z4706,Z1168,Z1168⟩,⟨(R u108 Z2284 108),Z5370,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3049 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4020,Z7807,(R u79 Z543 79)⟩,⟨Z1452,Z4838,Z1452,Z1452⟩,⟨(R u113 Z2540 113),Z5736,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3208,Z7106,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z744 79),Z4206,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1756 102),Z5040,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2707 49),(R (R Z6177 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3397,Z7259,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,Z3661,(R (R Z7495 u24 24) u88 88),Z152⟩,⟨Z1000,Z4494,Z1000,Z1000⟩,⟨Z2128,Z5251,Z2128,Z2128⟩,⟨Z2912,(R Z6632 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3849,(R Z7691 u94 94),(R (R Z377 u6 6) u24 24)⟩,⟨(R u90 Z1265 90),Z4744,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2342 u110 110),Z5415,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u108 Z3100 108),(R Z6838 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4064,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1499,Z4888,Z1499,Z1499⟩,⟨(R u113 Z2573 113),Z5836,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3249 127),(R Z7167 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4256,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1848 100),Z5076,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2757,Z6256,Z2757,Z2757⟩,⟨Z3463,Z7291,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7343 u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4312,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),Z5141,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),(R (R Z6364 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3722,(R (R Z7529 u24 24) u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1058,Z4546,Z1058,Z1058⟩,⟨(R u108 Z2164 108),Z5300,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2976,(R (R Z6750 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z455,Z3883,(R Z7734 u104 104),Z455⟩,⟨(R Z1362 u28 28),Z4772,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z5600,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u63 Z3139 63),Z7051,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4126,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4929,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z5968,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3269 63),(R (R Z7207 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R (R Z7398 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z913,Z4360,Z913,Z913⟩,⟨(R Z2001 u47 47),Z5185,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3765,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u70 Z1112 70),Z4652,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨(R u108 Z2217 108),Z5349,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z3010 90),(R (R Z6779 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z502 90),Z3984,(R Z7765 u110 110),(R u90 Z502 90)⟩,⟨(R u92 Z1429 92),Z4800,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2528 113),Z5690,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3186,(R (R Z7086 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u70 Z708 70),Z4172,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4991,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,Z6024,Z2684,Z2684⟩,⟨Z3324,(R (R Z7244 u94 94) u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R (R Z7440 u94 94) u110 110),(R u65 Z116 65)⟩,⟨Z966,Z4460,Z966,Z966⟩,⟨Z2089,Z5211,Z2089,Z2089⟩,⟨(R Z2882 u24 24),Z6564,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3820,(R Z7586 u94 94),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),Z4726,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,Z5394,Z2300,Z2300⟩,⟨(R u127 Z3061 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4038,(R (R Z7829 u104 104) u110 110),(R u79 Z556 79)⟩,⟨Z1456,Z4852,Z1456,Z1456⟩,⟨(R u49 Z2544 49),Z5746,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7122 u94 94),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z748 79),Z4226,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z5058,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6192 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3415,(R Z7268 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3680,(R (R Z7500 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R u92 Z1010 92),Z4506,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2134,Z5260,Z2134,Z2134⟩,⟨(R u49 Z2921 49),(R Z6648 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3861,(R Z7696 u94 94),(R u70 Z390 70)⟩,⟨Z1273,Z4750,Z1273,Z1273⟩,⟨Z2347,Z5436,Z2347,Z2347⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6845,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u92 Z605 92),Z4078,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1508,Z4901,Z1508,Z1508⟩,⟨(R u113 Z2577 113),Z5844,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3253 127),(R Z7177 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4270,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5082,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2774 u38 38),Z6272,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3488,(R Z7296 u94 94),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4292,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,Z5091,Z1871,Z1871⟩,⟨(R Z2779 u38 38),(R (R Z6294 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u100 Z183 100),Z3697,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u100 Z183 100)⟩,⟨Z1025,Z4524,Z1025,Z1025⟩,⟨Z2143,Z5267,Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6672,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R Z7709 u94 94),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4757,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2355,Z5463,Z2355,Z2355⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z6870 u110 110),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4098,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨Z1516,Z4906,Z1516,Z1516⟩,⟨(R u49 Z2597 49),Z5852,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3258 127),Z7187,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R Z7351 u94 94),(R u65 Z28 65)⟩,⟨Z877,Z4328,Z877,Z877⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5147,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2806,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R (R Z7537 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1072,Z4624,Z1072,Z1072⟩,⟨(R u108 Z2176 108),Z5310,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2990 u26 26),(R Z6757 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z472,Z3926,Z7742,Z472⟩,⟨(R u92 Z1375 92),Z4781,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2510 49),Z5637,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3153 127),Z7062,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,⟨(R Z1629 u28 28),Z4936,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2658,Z5990,Z2658,Z2658⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7213 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3598,(R (R Z7405 u24 24) u88 88),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z4422,Z935,Z935⟩,⟨(R Z2025 u104 104),Z5193,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6496 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3793,(R (R Z7556 u24 24) u88 88),Z300⟩,⟨Z1142,Z4672,Z1142,Z1142⟩,⟨Z2241,Z5360,Z2241,Z2241⟩,⟨(R u63 Z3023 63),Z6790,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z513 15),Z3998,(R Z7781 u104 104),(R u15 Z513 15)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4810,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2533 113),Z5725,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3196,(R (R Z7092 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),Z4186,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5009,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2691,(R (R Z6116 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3352,Z7249,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,Z7478,(R u65 Z128 65)⟩,⟨Z974,Z4472,Z974,Z974⟩,⟨Z2110,Z5240,Z2110,Z2110⟩,⟨Z2896,Z6600,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R Z7612 u104 104),(R u79 Z346 79)⟩,⟨Z1247,Z4734,Z1247,Z1247⟩,⟨Z2314,Z5401,Z2314,Z2314⟩,⟨Z3073,(R Z6829 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z576,Z4048,Z7852,Z576⟩,⟨Z1471,Z4858,Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z5818,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3234 63),(R Z7133 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4242,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1799 100),Z5066,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2738 113),Z6212,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3433,(R Z7277 u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R (R Z7314 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R Z810 u112 112),Z4303,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1892 u38 38),Z5127,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2788,Z6314,Z2788,Z2788⟩⟩,⟨⟨Z188,Z3706,(R (R (R Z7521 u24 24) u88 88) u94 94),Z188⟩,⟨Z1032,Z4528,Z1032,Z1032⟩,⟨Z2153,Z5290,Z2153,Z2153⟩,⟨(R u113 Z2955 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R (R Z7716 u94 94) u104 104),(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z4763,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u48 Z2364 48),Z5491,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6881,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u15 Z631 15),Z4112,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1525 u26 26),Z4918,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2622 113),Z5868,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3262 127),Z7193,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,(R Z7358 u110 110),(R u65 Z34 65)⟩,⟨(R Z888 u26 26),Z4342,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1978,Z5170,Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3758,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1081,Z4638,Z1081,Z1081⟩,⟨Z2189,Z5320,Z2189,Z2189⟩,⟨(R u90 Z2998 90),Z6764,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z484 u26 26),Z3974,(R (R Z7750 u104 104) u110 110),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4786,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2515 49),Z5655,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3164 127),(R Z7075 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4148,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1659,Z4949,Z1659,Z1659⟩,⟨(R Z2671 u36 36),Z5998,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3295 127),Z7219,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R (R Z7410 u24 24) u88 88),Z88⟩,⟨Z949,Z4438,Z949,Z949⟩,⟨(R u48 Z2038 48),Z5200,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2860,Z6534,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z3800,(R (R Z7564 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),Z4692,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5366,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3031 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4006,(R Z7797 u104 104),(R u15 Z525 15)⟩,⟨(R u92 Z1439 92),Z4827,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2537 113),Z5732,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3200,Z7099,Z3200,Z3200⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4196,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5036,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2700,Z6162,Z2700,Z2700⟩,⟨Z3366,Z7254,Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R (R Z7491 u24 24) u88 88),Z141⟩,⟨(R (R Z992 u24 24) u28 28),Z4488,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2121,Z5246,Z2121,Z2121⟩,⟨(R (R Z2909 u88 88) u104 104),Z6624,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z371,Z3845,(R Z7629 u110 110),Z371⟩,⟨(R Z1260 u26 26),Z4739,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2319 u47 47),Z5409,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6835 u94 94) u110 110),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4058,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1495 u94 94),Z4884,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2569 113),Z5829,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3241 63),(R Z7157 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4250,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,Z5072,Z1817,Z1817⟩,⟨Z2750,(R (R Z6240 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3456,(R Z7288 u110 110),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R (R Z7319 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4309,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),Z5136,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3718,(R (R Z7525 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1052,Z4536,Z1052,Z1052⟩,⟨(R Z2157 u44 44),Z5295,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2965,Z6747,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R (R Z7727 u94 94) u110 110),(R u65 Z449 65)⟩,⟨Z1355,Z4768,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5506,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3128 63),(R Z7046 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4120,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4924,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z5960,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3577,Z7387,(R u1 Z39 1)⟩,⟨(R u90 Z905 90),Z4350,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1989,Z5177,Z1989,Z1989⟩,⟨Z2829,(R (R Z6394 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3762,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u102 (R u70 Z286 70) 102)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4648,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5344,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u90 Z3006 90),(R Z6772 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z495 90),Z3981,Z7758,(R u90 Z495 90)⟩,⟨(R u92 Z1425 92),Z4796,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2525 113),Z5662,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3177,(R (R Z7082 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z696 u6 6),Z4164,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4963,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2679 100),Z6008,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3317,(R Z7240 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,Z7422,(R u1 Z101 1)⟩,⟨Z963,Z4450,Z963,Z963⟩,⟨(R (R Z2053 u36 36) u38 38),Z5206,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2871,(R Z6542 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z328 79),Z3814,(R (R Z7581 u94 94) u104 104),(R u79 Z328 79)⟩,⟨Z1171,Z4708,Z1171,Z1171⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5371,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4024,(R Z7814 u110 110),(R u79 Z550 79)⟩,⟨Z1453,Z4847,Z1453,Z1453⟩,⟨Z2541,Z5737,Z2541,Z2541⟩,⟨Z3214,(R Z7118 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z745 79),Z4208,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z5041,Z1765,Z1765⟩,⟨(R u49 Z2712 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3399,(R Z7261 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3663,(R (R (R Z7497 u24 24) u88 88) u110 110),Z158⟩,⟨(R u92 Z1004 92),Z4496,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2130,Z5253,Z2130,Z2130⟩,⟨(R u49 Z2914 49),(R (R Z6638 u104 104) u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3854,(R (R Z7693 u94 94) u110 110),(R Z378 u24 24)⟩,⟨(R u90 Z1267 90),Z4746,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2343 u110 110),Z5416,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u92 Z3101 92),(R Z6841 u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u92 Z599 92),Z4072,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1502,Z4893,Z1502,Z1502⟩,⟨(R u113 Z2574 113),Z5838,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3250 127),Z7171,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4262,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5077,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2764,Z6260,Z2764,Z2764⟩,⟨Z3464,Z7292,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R (R Z7346 u94 94) u104 104),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4318,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1907 102),Z5142,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2797,(R (R Z6366 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3724,(R (R Z7530 u24 24) u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1063,Z4548,Z1063,Z1063⟩,⟨(R u108 Z2165 108),Z5301,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2977,(R Z6753 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z459,Z3885,(R Z7737 u110 110),Z459⟩,⟨(R Z1363 u28 28),Z4773,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z5601,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 Z3140 63),Z7052,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4128,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4930,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z5970,Z2645,Z2645⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3591,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z917,Z4362,Z917,Z917⟩,⟨(R Z2002 u47 47),Z5186,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2841 127),Z6416,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3767,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u70 Z1121 70),Z4654,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨(R u108 Z2218 108),Z5351,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3011 90),Z6780,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z504 90),Z3986,Z7766,(R u90 Z504 90)⟩,⟨(R u92 Z1430 92),Z4802,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u113 Z2529 113),Z5692,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3188,(R (R Z7087 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4178,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4995,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2685 100),Z6028,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3325,(R Z7245 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7446 u104 104),(R u65 Z117 65)⟩,⟨Z967,Z4464,Z967,Z967⟩,⟨Z2095,Z5215,Z2095,Z2095⟩,⟨(R Z2883 u24 24),Z6568,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,(R Z7590 u104 104),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),Z4728,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2301,Z5396,Z2301,Z2301⟩,⟨(R u127 Z3062 127),(R Z6807 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4040,(R Z7837 u110 110),(R u79 Z557 79)⟩,⟨Z1457,Z4853,Z1457,Z1457⟩,⟨(R u49 Z2545 49),Z5750,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R Z7124 u94 94) u110 110),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z749 79),Z4228,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z5060,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),Z6196,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3417,Z7271,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3684,(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z167 u36 36)⟩,⟨(R u92 Z1011 92),Z4508,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2135,Z5261,Z2135,Z2135⟩,⟨(R u49 Z2929 49),(R Z6650 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3862,(R (R Z7701 u94 94) u110 110),(R (R Z404 u88 88) u104 104)⟩,⟨Z1274,Z4751,Z1274,Z1274⟩,⟨(R u48 Z2349 48),Z5447,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u108 Z3109 108),Z6846,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4080,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1509,Z4902,Z1509,Z1509⟩,⟨Z2593,Z5845,Z2593,Z2593⟩,⟨(R u127 Z3254 127),Z7178,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4272,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5083,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2775,(R Z6280 u110 110),Z2775,Z2775⟩,⟨Z3489,Z7297,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R (R Z7310 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),Z4294,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1885,Z5095,Z1885,Z1885⟩,⟨Z2781,(R (R Z6296 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u100 Z185 100),Z3701,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R u100 Z185 100)⟩,⟨Z1026,Z4525,Z1026,Z1026⟩,⟨Z2144,Z5285,Z2144,Z2144⟩,⟨(R u113 Z2947 113),(R Z6696 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3870,(R Z7710 u94 94),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4760,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2358,Z5481,Z2358,Z2358⟩,⟨(R u108 Z3114 108),Z6873,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨Z1520,Z4909,Z1520,Z1520⟩,⟨(R u49 Z2598 49),Z5856,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3259 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7352 u94 94),(R u65 Z29 65)⟩,⟨(R Z885 u26 26),Z4338,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5165,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u63 Z2808 63),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3745,(R (R Z7538 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1074,Z4628,Z1074,Z1074⟩,⟨(R u108 Z2177 108),Z5311,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2991 u26 26),(R Z6760 u110 110),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),Z3946,(R Z7744 u110 110),(R Z480 u26 26)⟩,⟨(R u92 Z1376 92),Z4782,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2511 49),Z5640,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3154 127),Z7067,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,Z4142,Z677,Z677⟩,⟨(R Z1630 u24 24),Z4940,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2662,Z5992,Z2662,Z2662⟩,⟨(R u127 Z3291 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3601,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u70 (R u65 Z68 65) 70)⟩,⟨Z940,Z4424,Z940,Z940⟩,⟨(R Z2027 u104 104),Z5195,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6500 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3794,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u15 Z302 15)⟩,⟨Z1145,Z4676,Z1145,Z1145⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5361,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3024 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4000,(R Z7783 u110 110),(R u15 Z517 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4811,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2534 113),Z5726,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3197,(R (R Z7093 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),Z4188,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),Z5011,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2692 100),(R Z6125 u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3357,(R Z7250 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R Z7484 u110 110),(R u65 Z129 65)⟩,⟨Z980,Z4482,Z980,Z980⟩,⟨Z2115,Z5241,Z2115,Z2115⟩,⟨(R Z2906 u104 104),(R Z6602 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z349,Z3831,Z7621,Z349⟩,⟨Z1248,Z4735,Z1248,Z1248⟩,⟨(R Z2316 u47 47),Z5402,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3082,(R Z6831 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R Z586 u28 28),Z4050,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1490,Z4876,Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z5820,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3236 63),Z7134,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4244,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1800 100),Z5068,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2739 113),(R Z6220 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3434,(R Z7279 u110 110),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u1 Z12 1)⟩,⟨Z811,Z4304,Z811,Z811⟩,⟨(R Z1894 u38 38),Z5130,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2789 102),(R (R Z6350 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3708,(R (R Z7522 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1037,Z4530,Z1037,Z1037⟩,⟨Z2154,Z5291,Z2154,Z2154⟩,⟨(R u113 Z2956 113),(R Z6737 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R (R Z7717 u94 94) u104 104),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4765,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2367,Z5492,Z2367,Z2367⟩,⟨Z3124,Z7037,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),Z4114,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4920,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z5872,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3263 127),(R Z7195 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3561,Z7360,Z35⟩,⟨(R Z889 u26 26),Z4343,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1983,Z5173,Z1983,Z1983⟩,⟨(R u63 Z2820 63),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3759,(R (R Z7543 u24 24) u88 88),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1083,Z4640,Z1083,Z1083⟩,⟨Z2203,Z5324,Z2203,Z2203⟩,⟨(R u90 Z3001 90),(R (R Z6765 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z485 u26 26),Z3976,(R Z7753 u104 104),(R Z485 u26 26)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4788,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2518 49),Z5656,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3165 127),(R Z7078 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4158,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4951,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),Z6000,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R u127 Z3297 127),(R Z7220 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7412 u94 94),(R u1 Z89 1)⟩,⟨Z950,Z4440,Z950,Z950⟩,⟨(R u48 Z2039 48),Z5201,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2862,Z6536,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z315 15),Z3810,(R (R Z7565 u24 24) u88 88),(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),Z4700,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5367,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3037 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4008,(R Z7802 u104 104),(R u15 Z531 15)⟩,⟨(R u92 Z1445 92),Z4831,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2538 113),Z5733,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3201,(R Z7100 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),Z4202,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5037,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2701 49),Z6168,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3392,Z7255,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3649,(R (R Z7493 u24 24) u88 88),Z146⟩,⟨(R u92 Z998 92),Z4490,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2122,Z5247,Z2122,Z2122⟩,⟨(R (R Z2910 u88 88) u104 104),Z6628,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3847,Z7630,(R (R Z374 u6 6) u24 24)⟩,⟨(R u90 Z1262 90),Z4740,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2338,Z5410,Z2338,Z2338⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6836 u94 94),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4060,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1496 u94 94),Z4886,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2571 113),Z5831,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7159 u110 110),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4252,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5073,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2753,Z6244,Z2753,Z2753⟩,⟨Z3458,(R Z7289 u110 110),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z7321 u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4310,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),Z5137,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2794,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z213 1),Z3719,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u1 Z213 1)⟩,⟨Z1053,Z4542,Z1053,Z1053⟩,⟨(R Z2159 u44 44),Z5296,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2966,Z6748,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R (R Z7729 u94 94) u110 110),(R u65 Z450 65)⟩,⟨Z1356,Z4769,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5507,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3136 63),Z7047,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4122,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4925,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z5962,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7205 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R Z7392 u110 110),(R u1 Z43 1)⟩,⟨(R u90 Z907 90),Z4352,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1990,Z5180,Z1990,Z1990⟩,⟨(R u127 Z2834 127),(R (R Z6398 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z287 70),Z3763,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R u70 Z287 70)⟩,⟨(R u70 Z1108 70),Z4649,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5345,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3008,(R Z6775 u110 110),Z3008,Z3008⟩⟩,⟨⟨(R u90 Z497 90),Z3982,(R Z7763 u110 110),(R u90 Z497 90)⟩,⟨(R u92 Z1427 92),Z4797,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2526 113),Z5680,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3182,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R Z697 u6 6),Z4168,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4965,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2681 100),(R Z6016 u110 110),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3318,(R (R Z7241 u94 94) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z7434 u94 94),(R u1 Z104 1)⟩,⟨Z964,Z4452,Z964,Z964⟩,⟨Z2083,Z5207,Z2083,Z2083⟩,⟨Z2880,(R Z6544 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z331 79),Z3816,(R (R Z7584 u94 94) u110 110),(R u79 Z331 79)⟩,⟨Z1174,Z4722,Z1174,Z1174⟩,⟨(R (R u108 Z2291 108) u112 112),Z5372,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3056 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4028,(R (R Z7819 u104 104) u110 110),(R u79 Z551 79)⟩,⟨Z1454,Z4848,Z1454,Z1454⟩,⟨(R u49 Z2542 49),Z5740,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3224 u110 110),(R Z7119 u94 94),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z746 79),Z4210,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,Z5055,Z1782,Z1782⟩,⟨(R u49 Z2717 49),(R (R Z6180 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3412,(R Z7265 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3665,(R (R Z7498 u24 24) u88 88),(R Z163 u36 36)⟩,⟨(R u92 Z1005 92),Z4502,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2131,Z5256,Z2131,Z2131⟩,⟨(R u49 Z2917 49),(R (R Z6640 u104 104) u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3858,(R Z7694 u94 94),(R (R Z379 u6 6) u24 24)⟩,⟨(R u90 Z1268 90),Z4748,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2344 u110 110),Z5417,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u108 Z3105 108),Z6842,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4074,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨Z1503,Z4896,Z1503,Z1503⟩,⟨(R u113 Z2575 113),Z5840,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3251 127),Z7173,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4264,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5080,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2766,Z6264,Z2766,Z2766⟩,⟨Z3465,(R (R Z7293 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R Z7347 u94 94),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4320,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5143,Z1923,Z1923⟩,⟨(R u102 Z2798 102),(R (R Z6368 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3733,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1064,Z4550,Z1064,Z1064⟩,⟨(R u108 Z2166 108),Z5304,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2979,Z6754,Z2979,Z2979⟩⟩,⟨⟨Z460,Z3886,Z7739,Z460⟩,⟨(R Z1364 u28 28),Z4776,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z5605,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3149,(R (R Z7054 u24 24) u88 88),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z659 79),Z4130,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z4932,Z1606,Z1606⟩,⟨Z2647,(R (R Z5974 u24 24) u88 88),Z2647,Z2647⟩,⟨(R u63 Z3271 63),(R (R Z7209 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R (R Z7401 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z922,Z4364,Z922,Z922⟩,⟨Z2015,Z5190,Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6428,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3771,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u102 (R u70 Z292 70) 102)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4656,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u108 Z2219 108),Z5352,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3012,Z6783,Z3012,Z3012⟩⟩,⟨⟨(R u90 Z505 90),Z3988,Z7767,(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4805,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2530 113),Z5705,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3189,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z726 15),Z4180,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5001,Z1712,Z1712⟩,⟨(R u100 Z2687 100),Z6104,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3326,(R Z7246 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R Z7449 u110 110),(R u65 Z118 65)⟩,⟨Z969,Z4466,Z969,Z969⟩,⟨Z2096,Z5220,Z2096,Z2096⟩,⟨(R Z2884 u24 24),Z6570,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3826,(R Z7593 u110 110),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),Z4730,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2302,Z5397,Z2302,Z2302⟩,⟨(R u127 Z3063 127),Z6808,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,Z4042,(R Z7839 u110 110),Z562⟩,⟨Z1464,Z4854,Z1464,Z1464⟩,⟨(R u49 Z2546 49),Z5751,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z7125 u94 94),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z750 79),Z4232,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1796 100),Z5061,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2731 113),Z6200,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3418,(R Z7272 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3688,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u100 Z174 100)⟩,⟨(R u92 Z1016 92),Z4510,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2136,Z5263,Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R Z6652 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z3863,(R Z7703 u94 94),Z406⟩,⟨Z1280,Z4752,Z1280,Z1280⟩,⟨(R u48 Z2351 48),Z5457,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u92 Z3110 92),Z6847,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4092,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z1510,Z4903,Z1510,Z1510⟩,⟨Z2594,Z5846,Z2594,Z2594⟩,⟨(R u127 Z3255 127),(R Z7181 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4282,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u100 Z1860 100),Z5085,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2776 u38 38),Z6284,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3491,Z7301,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3503,(R (R Z7311 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z790 79),Z4296,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1886,Z5099,Z1886,Z1886⟩,⟨(R u102 Z2782 102),(R Z6308 u94 94),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u100 Z186 100),Z3703,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u100 Z186 100)⟩,⟨Z1027,Z4526,Z1027,Z1027⟩,⟨Z2145,Z5286,Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R Z6700 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R (R Z7712 u94 94) u104 104),(R u65 Z434 65)⟩,⟨(R u90 Z1323 90),Z4761,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u48 Z2360 48),Z5488,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u92 Z3115 92),(R Z6878 u110 110),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z621 15),Z4104,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1522 u26 26),Z4910,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2610 49),Z5866,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3260 127),(R Z7191 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,(R Z7355 u104 104),(R u65 Z30 65)⟩,⟨(R Z886 u26 26),Z4340,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5167,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u63 Z2811 63),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1075,Z4630,Z1075,Z1075⟩,⟨(R u108 Z2178 108),Z5312,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2992,Z6762,Z2992,Z2992⟩⟩,⟨⟨(R Z482 u26 26),Z3954,Z7747,(R Z482 u26 26)⟩,⟨(R u92 Z1377 92),Z4783,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u49 Z2512 49),Z5644,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3162 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z678,Z4144,Z678,Z678⟩,⟨(R (R Z1631 u24 24) u28 28),Z4941,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2665,Z5994,Z2665,Z2665⟩,⟨(R u127 Z3292 127),(R Z7216 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R (R Z7408 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z943,Z4426,Z943,Z943⟩,⟨(R Z2028 u104 104),Z5196,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,(R (R Z6508 u94 94) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z3795,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u15 Z305 15)⟩,⟨Z1148,Z4684,Z1148,Z1148⟩,⟨(R u108 Z2271 108),Z5362,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4002,Z7786,(R u15 Z518 15)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4812,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2535 113),Z5729,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3198,(R (R Z7094 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),Z4190,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1737 u38 38),Z5029,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2693 100),Z6132,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3359,Z7251,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7485 u110 110),(R u65 Z130 65)⟩,⟨Z986,Z4484,Z986,Z986⟩,⟨Z2116,Z5244,Z2116,Z2116⟩,⟨(R Z2907 u88 88),Z6608,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z353,Z3832,Z7622,Z353⟩,⟨(R Z1257 u26 26),Z4736,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2317 u47 47),Z5405,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3092 u44 44),(R (R Z6832 u94 94) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4052,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1491,Z4881,Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z5821,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3237 63),(R Z7152 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4246,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1801 100),Z5070,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2744 113),Z6232,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3437,Z7282,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R (R Z7317 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4306,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),Z5131,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2790,(R (R Z6352 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z207 1),Z3710,(R (R Z7523 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z1048,Z4532,Z1048,Z1048⟩,⟨Z2155,Z5292,Z2155,Z2155⟩,⟨(R u113 Z2958 113),Z6738,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R (R Z7719 u94 94) u110 110),(R u65 Z446 65)⟩,⟨(R (R u90 Z1339 90) u94 94),Z4766,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R Z2373 u38 38),Z5493,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3125 63),(R (R Z7039 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4116,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4921,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z5890,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3264,(R Z7198 u110 110),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7361,(R u1 Z37 1)⟩,⟨(R u90 Z901 90),Z4344,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1984,Z5175,Z1984,Z1984⟩,⟨(R u63 Z2823 63),(R (R Z6390 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3760,(R (R Z7544 u24 24) u88 88),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1085,Z4644,Z1085,Z1085⟩,⟨Z2204,Z5326,Z2204,Z2204⟩,⟨Z3002,Z6766,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z488 90),Z3978,(R Z7755 u110 110),(R u90 Z488 90)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4791,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2519 49),Z5660,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3166 127),Z7079,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,Z4160,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4955,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),(R Z6002 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨(R u127 Z3299 127),(R Z7238 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7413,(R u1 Z91 1)⟩,⟨Z960,Z4444,Z960,Z960⟩,⟨Z2040,Z5202,Z2040,Z2040⟩,⟨Z2865,Z6538,Z2865,Z2865⟩⟩,⟨⟨(R u15 Z318 15),Z3811,(R (R Z7566 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1167,Z4704,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5368,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3045 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4018,(R Z7804 u110 110),(R u79 Z539 79)⟩,⟨Z1447,Z4837,Z1447,Z1447⟩,⟨(R u113 Z2539 113),Z5735,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3203,Z7101,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),Z4204,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1755 102),Z5039,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2706 49),Z6172,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3395,Z7256,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z147,Z3651,(R (R (R Z7494 u24 24) u88 88) u104 104),Z147⟩,⟨Z999,Z4492,Z999,Z999⟩,⟨Z2125,Z5250,Z2125,Z2125⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6630 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3848,(R (R Z7690 u94 94) u104 104),(R (R Z376 u6 6) u24 24)⟩,⟨(R u90 Z1264 90),Z4743,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2339,Z5411,Z2339,Z2339⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6837 u94 94),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4062,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1497 u94 94),Z4887,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2572 113),Z5835,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),Z7160,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4254,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1847 100),Z5075,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2755,(R Z6252 u94 94),Z2755,Z2755⟩,⟨Z3460,Z7290,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7322,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4311,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1905 102),Z5140,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2795 102),(R (R Z6362 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z218 u6 6),Z3721,(R (R Z7528 u24 24) u88 88),(R Z218 u6 6)⟩,⟨Z1057,Z4544,Z1057,Z1057⟩,⟨(R Z2162 u44 44),Z5297,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2968,Z6749,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R Z7731 u94 94),(R u65 Z452 65)⟩,⟨Z1357,Z4771,Z1357,Z1357⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z5595,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u63 Z3137 63),(R Z7049 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4124,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4926,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z5964,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3268 63),(R (R Z7206 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,Z7395,(R u1 Z44 1)⟩,⟨(R u90 Z908 90),Z4358,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1996,Z5184,Z1996,Z1996⟩,⟨(R u127 Z2837 127),(R (R Z6400 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3764,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1109,Z4651,Z1109,Z1109⟩,⟨(R (R Z2214 u44 44) u47 47),Z5346,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u90 Z3009 90),Z6777,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z501 90),Z3983,(R Z7764 u110 110),(R u90 Z501 90)⟩,⟨(R u92 Z1428 92),Z4798,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u113 Z2527 113),Z5688,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3184,(R (R Z7085 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u70 Z702 70),Z4170,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4984,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2683 100),Z6022,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3320,(R Z7242 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R Z7437 u94 94) u104 104),(R u65 Z115 65)⟩,⟨Z965,Z4458,Z965,Z965⟩,⟨Z2084,Z5209,Z2084,Z2084⟩,⟨(R Z2881 u24 24),Z6548,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3817,(R Z7585 u94 94),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),Z4724,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,Z5390,Z2295,Z2295⟩,⟨(R u127 Z3057 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4032,(R Z7822 u104 104),(R u79 Z555 79)⟩,⟨Z1455,Z4851,Z1455,Z1455⟩,⟨(R u49 Z2543 49),Z5744,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3225 u94 94),(R Z7120 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4224,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z5057,Z1783,Z1783⟩,⟨(R u49 Z2718 49),Z6184,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3413,Z7266,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3668,(R (R Z7499 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1006,Z4504,Z1006,Z1006⟩,⟨Z2133,Z5257,Z2133,Z2133⟩,⟨(R u49 Z2920 49),(R Z6646 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u70 Z380 70),Z3860,(R Z7695 u94 94),(R u70 Z380 70)⟩,⟨(R u90 Z1271 90),Z4749,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2345 u110 110),Z5432,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u92 Z3106 92),(R Z6844 u110 110),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u108 Z604 108),Z4076,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1504,Z4897,Z1504,Z1504⟩,⟨(R u113 Z2576 113),Z5842,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3252 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4266,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u100 Z1854 100),Z5081,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2768,(R Z6268 u104 104),Z2768,Z2768⟩,⟨Z3467,Z7294,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,(R (R Z7349 u94 94) u110 110),(R u65 Z26 65)⟩,⟨Z864,Z4322,Z864,Z864⟩,⟨(R u102 Z1956 102),Z5145,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2799 102),(R (R Z6370 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3735,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1070,Z4552,Z1070,Z1070⟩,⟨Z2170,Z5305,Z2170,Z2170⟩,⟨(R Z2987 u26 26),Z6755,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z463,Z3914,Z7740,Z463⟩,⟨(R Z1366 u28 28),Z4777,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z5625,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u127 Z3151 127),(R Z7057 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4132,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1627 u24 24) u28 28),Z4934,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2652,(R (R Z5976 u24 24) u88 88),Z2652,Z2652⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7211 u24 24) u88 88) u110 110),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,(R (R Z7403 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z925,Z4366,Z925,Z925⟩,⟨Z2016,Z5191,Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z6442,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3773,(R (R Z7554 u24 24) u88 88),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1129,Z4664,Z1129,Z1129⟩,⟨(R u108 Z2223 108),Z5355,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,Z6784,Z3018,Z3018⟩⟩,⟨⟨Z507,Z3990,Z7768,Z507⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4806,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2531 113),Z5706,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3194,(R (R Z7089 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),Z4182,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5004,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2689 100),Z6108,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3327,(R Z7247 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7452,(R u65 Z126 65)⟩,⟨Z970,Z4468,Z970,Z970⟩,⟨Z2107,Z5221,Z2107,Z2107⟩,⟨(R Z2885 u24 24),(R Z6574 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3827,Z7595,(R u79 Z343 79)⟩,⟨Z1181,Z4732,Z1181,Z1181⟩,⟨Z2312,Z5398,Z2312,Z2312⟩,⟨Z3068,Z6815,Z3068,Z3068⟩⟩,⟨⟨Z565,Z4044,Z7841,Z565⟩,⟨Z1465,Z4856,Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z5752,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z7127 u94 94),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z751 79),Z4234,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),Z5062,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2732 113),Z6204,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3420,(R (R Z7274 u104 104) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3690,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u100 Z177 100)⟩,⟨(R Z1019 u88 88),Z4512,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2141,Z5265,Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R Z6660 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3864,(R (R Z7705 u94 94) u104 104),(R u1 Z411 1)⟩,⟨Z1287,Z4753,Z1287,Z1287⟩,⟨(R u48 Z2352 48),Z5461,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u108 Z3111 108),(R Z6863 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u92 Z608 92),Z4094,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1514,Z4904,Z1514,Z1514⟩,⟨(R u49 Z2595 49),Z5850,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3256 127),(R Z7184 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4288,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5086,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2777 u38 38),Z6288,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3493,(R Z7303 u110 110),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37031 ok37031)
