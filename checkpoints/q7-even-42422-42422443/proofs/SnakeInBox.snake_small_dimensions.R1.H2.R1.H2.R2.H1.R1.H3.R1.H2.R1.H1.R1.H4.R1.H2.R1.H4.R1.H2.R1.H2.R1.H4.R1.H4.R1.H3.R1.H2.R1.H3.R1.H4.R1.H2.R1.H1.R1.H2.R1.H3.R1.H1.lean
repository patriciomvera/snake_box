import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s32318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 8043564126041450856472) (lf 15100813465) (lf 15100813465)) (node (lf 99740291179273090748661770) (lf 119860189937740) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200706664) (lf 76974940848136) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10268844169) (lf 3252619) (lf 10268844169) (lf 10268844169)) (node (lf 96218744414351) (lf 8043744270026546003992) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151175) (lf 131956025983066) (lf 5839151175) (lf 5839151175)) (node (lf 8658034793) (lf 91269397528596) (lf 8658034793) (lf 8658034793))) (node (node (lf 5570256915) (lf 12483584058) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023607) (lf 1080963973643681844) (lf 66524816023607) (lf 66524816023607)) (node (lf 8657838173) (lf 1044912086343999500) (lf 8657838173) (lf 8657838173)) (node (lf 1056891) (lf 129754989428796) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 900803498021683216) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 136351656640566) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257865) (lf 1099000915765919782) (lf 15638257865) (lf 15638257865)) (node (lf 3440913) (lf 8707773037675025088580) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3227987) (lf 1335435) (lf 1335435)) (node (lf 11745419399) (lf 900819991233216536) (lf 11745419399) (lf 11745419399)) (node (lf 59928551710733) (lf 1008923977697722454) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 127552476479496) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 89619861766160) (lf 11476885643) (lf 11476885643)) (node (lf 63225610018867) (lf 11677368366) (lf 63225610018867) (lf 63225610018867)) (node (lf 189124053827670) (lf 9298240000213807661152) (lf 189124053827670) (lf 189124053827670)) (node (lf 2056315) (lf 8707745989688981749780) (lf 2056315) (lf 2056315))) (node (node (lf 10182836929063844724740) (lf 13422395427) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 1135012667535654964) (lf 16711622809) (lf 16711622809)) (node (lf 1925351) (lf 891794096455729172) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 127557442535506) (lf 2056383) (lf 2056383))) (node (node (lf 12684796045) (lf 9664102416) (lf 12684796045) (lf 12684796045)) (node (lf 1663171) (lf 12482871354) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1004406083345154104) (lf 16846266603) (lf 16846266603)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 127555698213000) (lf 7600923333064909127704) (lf 127555698213000) (lf 127555698213000)) (node (lf 13893197967) (lf 14630469708) (lf 13893197967) (lf 13893197967)) (node (lf 13724936103172250681444) (lf 108861046964236) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 89620398637080) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834773) (lf 109962840342574) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855819) (lf 882780300131205128) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 103365502009386) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 123156241842252) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 1135020364117164084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906709733) (lf 14966669354) (lf 15906709733) (lf 15906709733)) (node (lf 8657969249) (lf 6936804531906789441586) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 981894679593959440) (lf 778267) (lf 778267)) (node (lf 12027736550504854511682) (lf 1008916280579457088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389501005) (lf 1004413780731969604) (lf 8389501005) (lf 8389501005)) (lf 3227955))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 7315218445) (lf 10201169944) (lf 7315218445) (lf 7315218445)) (node (lf 131956429406352) (lf 123159127523406) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130803) (lf 8707709956493916209164) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784712) (lf 10939367476) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 9298086850338686091310) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567320846287716428) (lf 765688908842614796) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 141304224719085) (lf 134152364916786) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094446217) (lf 16107724912) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559227) (lf 8855301946572114755638) (lf 12953559227) (lf 12953559227)) (node (lf 16040911047) (lf 14094426194) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 8707854095871248138296) (lf 3195139) (lf 3195139))) (node (node (lf 1826967) (lf 136349106503696) (lf 1826967) (lf 1826967)) (node (lf 13490512069) (lf 123158187999296) (lf 13490512069) (lf 13490512069)) (node (lf 16175194347) (lf 1044946171204460618) (lf 16175194347) (lf 16175194347)) (lf 3440961)))) (node (node (node (node (lf 548869) (lf 3260747) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 819738698689445912) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 138551887888460) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 81372987424776) (lf 16175194345) (lf 16175194345))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433745) (lf 9150566928849641881624) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 136354475212896) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 103364025614356) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 1135009371618508858) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 109963645501492) (lf 66524279119897) (lf 66524279119897)) (node (lf 1153045214564941984) (lf 12819005460) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007711) (lf 120959433146436) (lf 1007711) (lf 1007711))) (node (node (lf 10403094669) (lf 9150269686876188377104) (lf 10403094669) (lf 10403094669)) (node (lf 141300197728441) (lf 9150593966940080570422) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241481) (lf 945860936517435434) (lf 15638241481) (lf 15638241481)) (node (lf 3522835) (lf 9003074065242245660740) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 8264961083723387158552) (lf 15503515783) (lf 15503515783)) (node (lf 59929625468941) (lf 1080983770759037018) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846332147) (lf 7453367386077380771848) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 109962102702096) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 7084369475098456277038) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 134155384815679) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9003074038853966594068) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876933) (lf 1638435) (lf 10268876933) (lf 10268876933)) (node (lf 32439015923739) (lf 117661166649396) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 945837291984273428) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 129757136912476) (lf 1958111) (lf 1958111))) (node (node (lf 846764701211852940) (lf 1134986279256490000) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1459208065340948484) (lf 8265069188806141919290) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040943787) (lf 990893079467360312) (lf 16040943787) (lf 16040943787)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 7181033515) (lf 8855301930079440338968) (lf 7181033515) (lf 7181033515)) (node (lf 8781650092016033906830) (lf 16912449612) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566708) (lf 127552744914956) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745239183) (lf 83567984271384) (lf 11745239183) (lf 11745239183)) (node (lf 64325524332597) (lf 1008916279371497518) (lf 64325524332597) (lf 64325524332597)) (node (lf 8191345281055680184474) (lf 1004413776705437704) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 115460130095146) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7896026202252887867526) (lf 13826023502) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 16107044916) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 14966784056) (lf 15906676933) (lf 15906676933)) (node (lf 17249050865) (lf 7748479288848530505784) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 927820693310636048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 927847081589702720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 1044942872669577284) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359031))) (node (node (node (lf 1188959098322862084) (lf 3408241) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 164933992267788) (lf 1116976278525280280) (lf 164933992267788) (lf 164933992267788)) (node (lf 63228026183699) (lf 8043744299713359953998) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880279) (lf 8117450174931155845132) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 138549404860468) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 131953073193006) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 1004406080392364044) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 111063023042616) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 828746454143238280) (lf 1008923975214694486) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138551351550138) (lf 13423263798) (lf 138551351550138) (lf 138551351550138)) (node (lf 15503777959) (lf 14764728412) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 8117450201319434911804) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 9150548910053085855760) (lf 2214797329) (lf 2214797329)) (node (lf 128106595147913) (lf 8265105220901695832128) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943823) (lf 1099000918181838922) (lf 16040943823) (lf 16040943823)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 10200973336) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 1117005970708299854) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 97865662087176) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033271307) (lf 3473789) (lf 5033271307) (lf 5033271307)) (node (lf 1581201) (lf 9298167903037351002136) (lf 1581201) (lf 1581201)) (node (lf 999917328870719638) (lf 138555109113976) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641238713) (lf 115458653700116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 12886237248) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719513) (lf 109964048203828) (lf 106115288719513) (lf 106115288719513)) (node (lf 942183) (lf 860285395295158292) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 120959567364166) (lf 2105595) (lf 2105595))) (node (node (lf 14832328845) (lf 783705505100316688) (lf 14832328845) (lf 14832328845)) (node (lf 17248559289) (lf 864793388137316410) (lf 17248559289) (lf 17248559289)) (node (lf 9150666052579048063176) (lf 882803389875388466) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326229) (lf 9003074068540780544074) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 1908903) (lf 7084387477402337886232) (lf 1908903) (lf 1908903)) (node (lf 12249124504285601103884) (lf 1135043458961997944) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880243) (lf 81373255860236) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797105876965343236) (lf 13087408144) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 837769598262853778) (lf 7600896323561772761134) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104575551798932480008470554) (lf 12818907144) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598971) (lf 107763280150566) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 123158725419104) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 138551887888436) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 1044916484390510612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 134156257230956) (lf 2105473) (lf 2105473))) (node (node (lf 990895282450497676) (lf 102264245534736) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125907571875973) (lf 131953878499386) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224444023324234301610) (lf 909830485197799484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 129205167022219) (lf 927851484602286104) (lf 129205167022219) (lf 129205167022219)) (node (lf 16175079631) (lf 1080987063388209228) (lf 16175079631) (lf 16175079631)) (node (lf 1135043461982863588) (lf 9002812825677532119052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 1008889885857701912) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 11677564974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 1044909887320743944) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 134151828045866) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410069) (lf 14362001443) (lf 3825410069) (lf 3825410069)) (node (lf 4094124085) (lf 1080983764853276724) (lf 4094124085) (lf 4094124085)) (node (lf 7047274567) (lf 13154115652) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 9002857885863061717048) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 7896134284241535614992) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 1080969471202000960) (lf 127008023060679) (lf 127008023060679)) (node (lf 138554371817700) (lf 909835982755938374) (lf 138554371817700) (lf 138554371817700)) (lf 3359035))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142112669538808283150) (lf 9150512885654113337368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470512453668770955282) (lf 9150593980134220103758) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 8707754992490189996044) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 963870386754863158) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 9150548926545760272430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 891789698409218060) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 129754720993336) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959644179) (lf 1135030262339436640) (lf 3959644179) (lf 3959644179)) (node (lf 516143) (lf 963870381587398710) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 15571083368) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 8707854098070271393852) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 783709901536215064) (lf 6509830161) (lf 6509830161)) (node (lf 15638012041) (lf 9150593972437638709312) (lf 15638012041) (lf 15638012041)) (node (lf 16040714415) (lf 1062964968028889170) (lf 16040714415) (lf 16040714415)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 1080947480969248792) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710789) (lf 16107765872) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974505) (lf 108860778528776) (lf 1974505) (lf 1974505))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 131954281660560) (lf 864786790262145070) (lf 131954281660560) (lf 131954281660560)) (node (lf 8120967255) (lf 9150666042126304673878) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 134150351650836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 1008911880586788928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 981890277923356724) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925349) (lf 1004406080929234964) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 120959835799626) (lf 2105535) (lf 2105535))) (node (node (lf 14832378005) (lf 9297942718657935556624) (lf 14832378005) (lf 14832378005)) (node (lf 614467) (lf 109963645648954) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 1044940128856637490) (lf 7449960523) (lf 7449960523)) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 1515657) (lf 9150422813661565763608) (lf 1515657) (lf 1515657)) (node (lf 12322920488879339945998) (lf 1008919572671742028) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 97865930522636) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1116982327450206224) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 8043645202929371578414) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 860280996443275272) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 120957419880486) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893319) (lf 1335372) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 131948912148532) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 12819152934) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 6936804527508742930474) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 9150449830861283524624) (lf 270351) (lf 270351)) (node (lf 1026930679425286276) (lf 109964048302144) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194661) (lf 1062952873400983612) (lf 7584194661) (lf 7584194661)) (lf 3506479))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 1008916277895102488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174882961) (lf 1135039055815114828) (lf 16174882961) (lf 16174882961)) (node (lf 138555110105316) (lf 8117396131735627300876) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1187857) (lf 13087653934) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 113261375242286) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057741) (lf 666609717040283660) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067245757) (lf 108863597101106) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101715094462613) (lf 15033172003) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311925) (lf 864791189114060854) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040927463) (lf 14966898758) (lf 16040927463) (lf 16040927463)) (node (lf 17248821441) (lf 8707755016679445807160) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 117657408552976) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 9150512907644345892928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211047) (lf 1062958370959122502) (lf 7584211047) (lf 7584211047)) (lf 3178813))) (node (node (node (lf 13490004103) (lf 3195253) (lf 13490004103) (lf 13490004103)) (node (lf 11745452175) (lf 123155503644696) (lf 11745452175) (lf 11745452175)) (node (lf 1089988771729391762) (lf 131955757547606) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8658034805) (lf 9002920912068589207564) (lf 8658034805) (lf 8658034805))) (node (node (lf 1204243) (lf 1116992774085738550) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 100060658843700) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 945832893937762316) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 111063291478076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269899) (lf 6420151563962208682000) (lf 1269899) (lf 1269899)) (node (lf 1564847) (lf 117659958689846) (lf 1564847) (lf 1564847)) (node (lf 1621361844068098148) (lf 16376127604) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326217) (lf 7453376426261984362564) (lf 3326217) (lf 3326217))) (node (node (lf 1581217) (lf 783709903146827800) (lf 1581217) (lf 1581217)) (node (lf 43435877294091) (lf 9298276011418640646208) (lf 43435877294091) (lf 43435877294091)) (node (lf 13577380161132323242088) (lf 1044956066809110620) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211591))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 90117) (lf 90117)) (node (lf 12953329809) (lf 8264925054926368129048) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 123158724870220) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192107241) (lf 7231754255613330292744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384971431) (lf 8855401009271242670104) (lf 131403384971431) (lf 131403384971431)) (node (lf 7986667591) (lf 136354072559706) (lf 7986667591) (lf 7986667591)) (node (lf 8121032761) (lf 93468420816916) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570453523) (lf 1008908582051905594) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 1116992771199516724) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 1062954524816015372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 134153036005436) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 7600743184681767469072) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 8855401025763917086774) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803301) (lf 882798991828877354) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457297) (lf 9002920942854914785348) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3277139) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 819738700165857304) (lf 15503581351) (lf 15503581351)) (node (lf 59929625468997) (lf 1080981571735781462) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 129751499767816) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 819744752043212816) (lf 13624369291) (lf 13624369291)) (node (lf 63225475784723) (lf 981880382318608430) (lf 63225475784723) (lf 63225475784723)) (node (lf 189122443132952) (lf 9298276029010826690656) (lf 189122443132952) (lf 189122443132952)) (node (lf 8389615707) (lf 8117477200926966628372) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243022085866012676) (lf 13423108172) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1116998273120780440) (lf 13422395444) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990887) (lf 909808494965243924) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 129756465823826) (lf 2023663) (lf 2023663))) (node (node (lf 14832279693) (lf 963849490866274320) (lf 14832279693) (lf 14832279693)) (node (lf 1728707) (lf 963872580610654266) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 882806688410271800) (lf 15906726091) (lf 15906726091)) (lf 3162411))) (node (node (node (lf 882786900221427845) (lf 3375457) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 15033172044) (lf 16040714439) (lf 16040714439)) (node (lf 13724936103172250681396) (lf 111060070252556) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301985295) (lf 837759151089598488) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 927851486078681134) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410684874907) (lf 891817738707189768) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 107763548586026) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 131952334995532) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 14362001460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 12819251250) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 8707908135768241799218) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 1008916277358231568) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 1080973874617516096) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110016824881924623630630988) (lf 945863680263340100) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309875))) (node (node (node (lf 13745036271623) (lf 3244397) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315365901) (lf 963853888912982040) (lf 7315365901) (lf 7315365901)) (node (lf 1080987069697294480) (lf 131955220676686) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712130791) (lf 7305793435686459179020) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971768328) (lf 119857706909748) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669491) (lf 117659421818926) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 828739303625916428) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 103366441533496) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6789122479188201341064) (lf 16644595832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 139101174472891) (lf 9150449851752004452406) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911015) (lf 14093639762) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 8707908139066776682552) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 138548129792016) (lf 1564815) (lf 1564815)) (node (lf 110514274869385) (lf 131954281152576) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 1062960575552520266) (lf 16175194343) (lf 16175194343)) (lf 3473729)))) (node (node (node (node (lf 155655) (lf 3293515) (lf 155655) (lf 155655)) (node (lf 319523) (lf 864774695634239512) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 13826064462) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974511) (lf 8707529810309797806088) (lf 1974511) (lf 1974511))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 1974447) (lf 9298140881439586730008) (lf 1974447) (lf 1974447)) (node (lf 118211661586583) (lf 138553498501216) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 107762072190996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 109964049014848) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 12482723892) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 9932890132) (lf 843877) (lf 843877)) (node (lf 974959) (lf 127556503011396) (lf 974959) (lf 974959))) (node (node (lf 12684845205) (lf 783705503489703952) (lf 12684845205) (lf 12684845205)) (node (lf 12953559201) (lf 9298167919530025418806) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803273) (lf 1044940128319766570) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178773) (lf 8707773038774536716358) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3473751) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8855256894083166552088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601153092) (lf 1117015866312949856) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443662547) (lf 8707745983091911983112) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957195) (lf 89619861962768) (lf 1140957195) (lf 1140957195)) (node (lf 92487031319405306755432466) (lf 7600878309163263246382) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 860264503768612872) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 93469628776486) (lf 16980599027) (lf 16980599027))) (node (node (lf 83572884127876) (lf 1638563) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665754) (lf 119860189937716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 1004418175557320724) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 134155183489116) (lf 1958079) (lf 1958079))) (node (node (lf 990879889287708812) (lf 7896026197850478526480) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11953940561512599404548) (lf 117660227125306) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250187) (lf 1062950674377728056) (lf 16846250187) (lf 16846250187)) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267569981440010) (lf 9150449835259330035736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101190345) (lf 1008923970718318668) (lf 15101190345) (lf 15101190345)) (node (lf 139104933028083) (lf 129751768203276) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 13087473688) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864341) (lf 1117002670428586030) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 945860934235734024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 120957688315946) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 1008919577168183374) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 16643981364) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 12819333180) (lf 16443547845) (lf 16443547845)) (node (lf 17249050849) (lf 8117414170323392626744) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 9664299024) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 12885524544) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 1062957271447494724) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424567))) (node (node (node (lf 1188963496369373188) (lf 3441009) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1351139265865924620) (lf 1134990677303197720) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12470512453668972421186) (lf 8265105228598277226574) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 8707745985290935238668) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187983) (lf 837769597188259894) (lf 1187983) (lf 1187983)) (node (lf 135801968320663) (lf 136351119769646) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553499295962) (lf 882782499154460684) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224522429) (lf 115461069619256) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 828750302635278472) (lf 1008926174237950042) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 532543) (lf 1008916279908368438) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 14967079004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 8707746011679214305340) (lf 3293443) (lf 3293443))) (node (node (lf 4362346521) (lf 8265123208911926280208) (lf 4362346521) (lf 4362346521)) (node (lf 15638012101) (lf 9298122889031309770816) (lf 15638012101) (lf 15638012101)) (node (lf 16040943791) (lf 990907373118521426) (lf 16040943791) (lf 16040943791)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 963853888912785432) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 14362935382) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952557) (lf 101164197019656) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033517067) (lf 3506557) (lf 5033517067) (lf 5033517067)) (node (lf 1974465) (lf 9150666008041444212760) (lf 1974465) (lf 1974465)) (node (lf 1108007568553951382) (lf 8265123247394833252438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 120956211920916) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 13087801408) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 105558217064500) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 801722103908155412) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 127556637229126) (lf 2105591) (lf 2105591))) (node (node (lf 14832607387) (lf 95667175669776) (lf 14832607387) (lf 14832607387)) (node (lf 9445602264933595545760) (lf 105565599039546) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 1004410480989077554) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 9003074085033454960744) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 837753098675372056) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 13825065036) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 9002677717688710758412) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 981874338628845584) (lf 9731940491) (lf 9731940491)) (node (lf 1089973376620322978) (lf 102266258800686) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961242) (lf 9127583752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 108862791794726) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175955) (lf 131954818441328) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 622644) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 1062930883168428052) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 8707755006783841157158) (lf 8658067577) (lf 8658067577))) (node (node (lf 990895282853150860) (lf 900825488254566416) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125357748953282) (lf 136351925076026) (lf 125357748953282) (lf 125357748953282)) (node (lf 1941613) (lf 1004413780195098684) (lf 1941613) (lf 1941613)) (lf 3408175))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (node (lf 837765199679471754) (lf 13423018008) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101190289) (lf 1117015860944044108) (lf 15101190289) (lf 15101190289)) (node (lf 138555110105330) (lf 6936804511016068513804) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892706439) (lf 1116982327987077144) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950966136852) (lf 963865983540887598) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 53332555817037) (lf 1062924286098661384) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792886373586534460) (lf 101167015591986) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214797321) (lf 14362894422) (lf 2214797321) (lf 2214797321)) (node (lf 68723570860085) (lf 1080987063388209204) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274535) (lf 14966882372) (lf 7047274535) (lf 7047274535)) (node (lf 17249018049) (lf 7453367412465659838520) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 8265069165716397735952) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 1116998268757835840) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168868) (lf 1004413780866187334) (lf 138554573168868) (lf 138554573168868)) (lf 3391803))) (node (node (node (lf 9731907719) (lf 3539313) (lf 9731907719) (lf 9731907719)) (node (lf 11142328850567594852366) (lf 9298086838244058185752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222074355730) (lf 9298167932724164952142) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 7748542315054057996300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187981) (lf 981884785264377910) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 9150593962542034059310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 909804096918732812) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 134152767569976) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107127827) (lf 1117024659922944112) (lf 6107127827) (lf 6107127827)) (node (lf 1581247) (lf 1008906378532192310) (lf 1581247) (lf 1581247)) (node (lf 1621357445551800420) (lf 15839256684) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178761) (lf 8707908141265799938108) (lf 3178761) (lf 3178761))) (node (node (lf 6510092321) (lf 6715398552731947221016) (lf 6510092321) (lf 6510092321)) (node (lf 1044945627757707400) (lf 9298167925027583557696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855513644349823500462) (lf 1062972121699680338) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1116976278525083672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 16644636792) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 111059801817096) (lf 2105585) (lf 2105585))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 109962840145966) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 9298276023513268551766) (lf 6510272537) (lf 6510272537)) (node (lf 1121531563521933496) (lf 8707691946493453205524) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1220629) (lf 1080969474624847936) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 1008911876090232884) (lf 12953526425) (lf 12953526425)) (node (lf 1990885) (lf 882786897200971796) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 127556905664586) (lf 2056439) (lf 2056439))) (node (node (lf 12684894349) (lf 819734300642934800) (lf 12684894349) (lf 12684894349)) (node (lf 680003) (lf 13423296570) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 1044932977064927282) (lf 8255266891) (lf 8255266891)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3178845) (lf 13221568645) (lf 13221568645)) (node (lf 1908921) (lf 9297996766251510611992) (lf 1908921) (lf 1908921)) (node (lf 12322920488879339913230) (lf 1117005965339246668) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306159669) (lf 101164465455116) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1140973579) (lf 1134996725959720976) (lf 1140973579) (lf 1140973579)) (node (lf 33538930286643) (lf 8265006131814288850990) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439131) (lf 801715506838388744) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 129753513033766) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282175639) (lf 622659) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 138546787221556) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 14966636582) (lf 7852630117) (lf 7852630117)) (node (lf 8658034801) (lf 8707691958588081111082) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 109960827076624) (lf 778273) (lf 778273)) (node (lf 125357547602052) (lf 13423345728) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930637) (lf 1098983325056270396) (lf 68727060930637) (lf 68727060930637)) (lf 3522863))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 1080973871933161496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429406408) (lf 1135043453861691468) (lf 131956429406408) (lf 131956429406408)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 100066497314868) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 7896134300734210031662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861196) (lf 12818939916) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105067180253) (lf 111062620389426) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101715094462601) (lf 15033172035) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389140541) (lf 7600923349557583544374) (lf 8389140541) (lf 8389140541)) (node (lf 16577798375) (lf 13557555274) (lf 16577798375) (lf 16577798375)) (node (lf 9482761497348356702400) (lf 8117477220718175928376) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826971) (lf 119856431841296) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 9298086860234290741312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 1099000917913403462) (lf 7584211023) (lf 7584211023)) (lf 3350935))) (node (node (node (lf 10268778629) (lf 3277173) (lf 10268778629) (lf 10268778629)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 136353804124246) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131113) (lf 8707809035685718540300) (lf 8121131113) (lf 8121131113))) (node (node (lf 3422724115) (lf 1135007172595253302) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 12214255668) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 1004418175020449804) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 115461338054716) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1532059) (lf 684626311687372816) (lf 1532059) (lf 1532059)) (node (lf 1581121) (lf 119858981978166) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 16375513183) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 8707755023276515573828) (lf 3326221) (lf 3326221))) (node (node (lf 1843361) (lf 7600842268271616311320) (lf 1843361) (lf 1843361)) (node (lf 58829979639883) (lf 113263120072780) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792662171752) (lf 1062970471157170268) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 9150368770466037219352) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 131954818023500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 7453115184498247565320) (lf 16175194349) (lf 16175194349))) (node (node (lf 13490069641) (lf 3539321) (lf 13490069641) (lf 13490069641)) (node (lf 8781505959233624260750) (lf 9298122867041077215256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839052823) (lf 138553095848026) (lf 5839052823) (lf 5839052823)) (node (lf 113643749955258445950943288) (lf 97866467393556) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82814444134824463330082835) (lf 1080966176089964602) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542169) (lf 1135007169977434164) (lf 35737953542169) (lf 35737953542169)) (node (lf 17248821469) (lf 1062926485121916940) (lf 17248821469) (lf 17248821469)) (node (lf 1056863) (lf 108864805060676) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 83572547584016) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 9298122883533751631926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835899593) (lf 891806191083634730) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490065) (lf 8707809066472044118084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3342675) (lf 1335443) (lf 1335443)) (node (lf 12282290311) (lf 7600878297068635340824) (lf 12282290311) (lf 12282290311)) (node (lf 51132458639373) (lf 1117010368754810966) (lf 51132458639373) (lf 51132458639373)) (node (lf 111830139851395719213236274) (lf 134149546344456) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624500363) (lf 837759150552727568) (lf 13624500363) (lf 13624500363)) (node (lf 63225878437907) (lf 1008901980485484590) (lf 63225878437907) (lf 63225878437907)) (node (lf 1549304248956272664) (lf 9298276037806919712880) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389615675) (lf 8707773011286746021908) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243022086067363844) (lf 13422395459) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1531963) (lf 113263120072756) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 1004413777510744084) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 134154512400466) (lf 2023647) (lf 2023647))) (node (node (lf 14832607381) (lf 1008885487811067920) (lf 14832607381) (lf 14832607381)) (node (lf 1613893) (lf 1008908577555447866) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1004410481391730744) (lf 15906726059) (lf 15906726059)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 7896071238244798824472) (lf 3959808043) (lf 3959808043)) (node (lf 13893165199) (lf 16107044940) (lf 13893165199) (lf 13893165199)) (node (lf 13724918087124272316468) (lf 115458116829196) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956875) (lf 864780748853870616) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 13423198254) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 891787499385962504) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 108863060230186) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 138549404860492) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 14630469684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241477) (lf 14966734898) (lf 15638241477) (lf 15638241477)) (node (lf 8657838145) (lf 7231970454783723536440) (lf 8657838145) (lf 8657838145))) (node (node (lf 516111) (lf 1117002668415320080) (lf 516111) (lf 516111)) (node (lf 12027736546106338197510) (lf 1117002671636545600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091627) (lf 1004418178778546244) (lf 139104396091627) (lf 139104396091627)) (lf 3375413))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (node (lf 164930771042316) (lf 1008889885857775640) (lf 164930771042316) (lf 164930771042316)) (node (lf 131956429357200) (lf 136353267253326) (lf 131956429357200) (lf 131956429357200)) (node (lf 16712130775) (lf 7453367388276404027404) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 123156241842228) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 119858445107246) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 1004403881369075724) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719037) (lf 107764488110136) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 720660063086346376) (lf 16912769148) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091067) (lf 9298023804341949300790) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 14966997074) (lf 16577781959) (lf 16577781959)) (node (lf 3227907) (lf 9003074058645175894072) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 8043744265628499492880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012103) (lf 136352327729216) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 1062960569982378058) (lf 16175194319) (lf 16175194319)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 109961363750936) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 963883583377424462) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177961) (lf 91268592222216) (lf 16175177961) (lf 16175177961))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 16174817455) (lf 8855446045267516456984) (lf 16174817455) (lf 16174817455)) (node (lf 135804116066455) (lf 136355548954736) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283625) (lf 108861583835156) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 105564055633984) (lf 14161191059) (lf 14161191059)) (node (lf 11511308769138242387992) (lf 1080966172666970164) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 942181) (lf 14966489108) (lf 942181) (lf 942181)) (node (lf 909407) (lf 129755526299716) (lf 909407) (lf 909407))) (node (node (lf 14832328853) (lf 7084333429808762830864) (lf 14832328853) (lf 14832328853)) (node (lf 17248559293) (lf 9150666024534118629430) (lf 17248559293) (lf 17248559293)) (node (lf 16712081641) (lf 1044928579018416170) (lf 16712081641) (lf 16712081641)) (node (lf 3195157) (lf 8707809069770579001418) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 1515687) (lf 9150404799263056248856) (lf 1515687) (lf 1515687)) (node (lf 12249124496039062568972) (lf 1135030264822464608) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662515) (lf 8707773004689676255240) (lf 16443662515) (lf 16443662515))) (node (node (lf 42332338626571) (lf 927831143100301328) (lf 42332338626571) (lf 42332338626571)) (node (lf 102816619585683) (lf 100067235512366) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978123) (lf 630578720997998600) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 101166210285606) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 1638595) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 123158724870196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 990873288258060308) (lf 1990851) (lf 1990851)) (node (lf 1827007) (lf 129757942218856) (lf 1827007) (lf 1827007))) (node (node (lf 990895282853200020) (lf 8264961079325340647440) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1459221259480481796) (lf 119859250413626) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 1099000916973879352) (lf 16846250155) (lf 16846250155)) (lf 3391789))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 9298023787849274884120) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174932169) (lf 1117010363385823308) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028069) (lf 134149814779916) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 963853888912646168) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299797) (lf 1135017068938100782) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 945830694914506760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 127554758180906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759285257) (lf 1080977171206242382) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575931) (lf 16912449588) (lf 4362575931) (lf 4362575931)) (node (lf 1099008067021611204) (lf 14966816828) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050817) (lf 8560136028093227171896) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319063) (lf 1008885487811264528) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 981890277923455040) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957302051044) (lf 1062972120760156228) (lf 131957302051044) (lf 131957302051044)) (lf 3522871))) (node (node (node (lf 1188963496839159814) (lf 3457393) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 164933992415244) (lf 113259898847256) (lf 164933992415244) (lf 164933992415244)) (node (lf 12470404365078690807826) (lf 8265123242996786741326) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 9002893890470824935436) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 864791194952532022) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 138550143057966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1004410478438940684) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 120958627840056) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 828750302635262088) (lf 1135026963804553306) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516155) (lf 1117002670965456950) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 15570821224) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 8117477222917199183932) (lf 3318163) (lf 3318163))) (node (node (lf 6509830169) (lf 9150593946049359642640) (lf 6509830169) (lf 6509830169)) (node (lf 13490495625) (lf 8265123235300205346880) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 1044950575089516626) (lf 16040911055) (lf 16040911055)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 981868287690702872) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 14631370842) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 103363220307976) (lf 1974509) (lf 1974509))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 1974417) (lf 9298239960631389061144) (lf 1974417) (lf 1974417)) (node (lf 1108007568553853078) (lf 8855446079352376918102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284712) (lf 127553281785876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 963875884313002048) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 12885426228) (lf 12416639129) (lf 12416639129)) (node (lf 106994141370981130044981282) (lf 860288693830090772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 129755660517446) (lf 2105583) (lf 2105583))) (node (node (lf 10805747853) (lf 7895990169053459496976) (lf 10805747853) (lf 10805747853)) (node (lf 565315) (lf 8265006138411358617658) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 909824987639660594) (lf 7315742795) (lf 7315742795)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 15637880999) (lf 102264782405656) (lf 15637880999) (lf 15637880999)) (node (lf 12322920488879339946054) (lf 963883575726948428) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315699) (lf 91268860657676) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 1008895936393117712) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177395601554) (lf 900825490267832366) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357895706) (lf 14966390792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 111061815083046) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 113260637044812) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 117653516156980) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 1062972117538930708) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 9003074048749571244070) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 105562780467216) (lf 270363) (lf 270363)) (node (lf 109964384813188) (lf 138550948364346) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129722712141) (lf 1004418178241675324) (lf 62129722712141) (lf 62129722712141)) (lf 3440943))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 963880281621315608) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079625) (lf 1135030259721961548) (lf 16175079625) (lf 16175079625)) (node (lf 136355885498596) (lf 7231952416195958210572) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892968591) (lf 1134996726496591896) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 1008901980485681198) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 1099000913752653832) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 103366038880306) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3825410057) (lf 14631067738) (lf 3825410057) (lf 3825410057)) (node (lf 8389107771) (lf 1135039055815114804) (lf 8389107771) (lf 8389107771)) (node (lf 7449927751) (lf 13289119814) (lf 7449927751) (lf 7449927751)) (node (lf 17248952545) (lf 8117450199120411656248) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 9150512881256066826256) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 1135012667535753280) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 945864779774967878) (lf 1957999) (lf 1957999)) (lf 3440955))) (node (node (node (lf 10268778631) (lf 3424627) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567594819598) (lf 117657945423896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 119861129461846) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 8117477196528920117260) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 1008906383028650038) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 864791188308672564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1004413776973873164) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 107764756545596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 1135039058432458864) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 1116992771199696950) (lf 1564859) (lf 1564859)) (node (lf 1621361843598311524) (lf 15838576735) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211529) (lf 9003056046445689634876) (lf 3211529) (lf 3211529))) (node (node (lf 1319065) (lf 7084333434206809341976) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 9150666030031676768320) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1098993770618060882) (lf 1974385) (lf 1974385)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1134990677303001112) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625469003) (lf 16913072252) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 115457848393736) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 95662612316206) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120885273) (lf 8855446081551400173658) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315186360) (lf 7453367392674450538516) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1243006692703223812) (lf 1116998271643877440) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711688377) (lf 1080969471201902644) (lf 16711688377) (lf 16711688377)) (node (lf 1876163) (lf 1004410478975811604) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 129755928952906) (lf 2056431) (lf 2056431))) (node (node (lf 14832377997) (lf 837748699420852240) (lf 14832377997) (lf 14832377997)) (node (lf 1614019) (lf 1008916280176803898) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 1062947375842844722) (lf 7181262891) (lf 7181262891)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3244381) (lf 10000375941) (lf 10000375941)) (node (lf 1908873) (lf 900825488791437336) (lf 1908873) (lf 1908873)) (node (lf 13893198023) (lf 1135020364117164108) (lf 13893198023) (lf 13893198023)) (node (lf 68727329415221) (lf 103363488743436) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140973575) (lf 783709901133471768) (lf 1140973575) (lf 1140973575)) (node (lf 31339638579221) (lf 9150449847353957941294) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139083) (lf 828737104602660872) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 97867943788586) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429659287) (lf 1597516) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109979) (lf 13825065012) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 12819185706) (lf 7315693637) (lf 7315693637)) (node (lf 8658034785) (lf 8707709972986590625834) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 13422952464) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 963880284305670208) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 891820484734795844) (lf 8389533805) (lf 8389533805)) (lf 3162419))) (node (node (node (lf 13356032135) (lf 3260777) (lf 13356032135) (lf 13356032135)) (node (lf 4093992973) (lf 1117002668952191000) (lf 4093992973) (lf 4093992973)) (node (lf 123159128375440) (lf 117661569302606) (lf 123159128375440) (lf 123159128375440)) (node (lf 8121147447) (lf 7231970430594467725324) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224988445433233416) (lf 102265520603188) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 8265069182209072152622) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567305453124927564) (lf 9396019212) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 139105067180221) (lf 127555295051826) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88520954912905) (lf 15033983072) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389107765) (lf 105565330604086) (lf 8389107765) (lf 8389107765)) (node (lf 15638257863) (lf 13556768842) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 8707773031077955321912) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 123154966773776) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 117660629778496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 1004418179181199434) (lf 7584210991) (lf 7584210991)) (lf 3375425))) (node (node (node (lf 110511187370117) (lf 3309941) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745419407) (lf 136349643374616) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 138552827412566) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 8707854071681992327180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 864793393975787578) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 981884780365135924) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 990896930777956364) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 120958896275516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1794203) (lf 6715299469142098378768) (lf 1794203) (lf 1794203)) (node (lf 11806208975238779568160) (lf 123157516910646) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835915977) (lf 16376389748) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375377) (lf 7748542345840383574084) (lf 3375377) (lf 3375377))) (node (node (lf 10805780625) (lf 95667712540696) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385855918146) (lf 1638476) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723052) (lf 1062970465587028060) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3260743))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (node (lf 15101075617) (lf 9297942723055982067736) (lf 15101075617) (lf 15101075617)) (node (lf 129207314800843) (lf 136352864600140) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 8707493781512778776584) (lf 16175194349) (lf 16175194349))) (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 1581231) (lf 8265123213309972791320) (lf 1581231) (lf 1581231)) (node (lf 103367511432038389123694614) (lf 131956428636256) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775554793) (lf 101165002326036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659219) (lf 1116994973108994106) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 864793387331960884) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101304993) (lf 1062972117002059788) (lf 15101304993) (lf 15101304993)) (node (lf 1007727) (lf 111063828348996) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 8264825971336519286800) (lf 14698373275) (lf 14698373275)) (node (lf 12953559225) (lf 8855446061760190873654) (lf 12953559225) (lf 12953559225)) (node (lf 16712016101) (lf 909820589593149482) (lf 16712016101) (lf 16712016101)) (node (lf 3522833) (lf 8707854102468317904964) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 100065759117336) (lf 15503646887) (lf 15503646887)) (node (lf 59928551661581) (lf 1008926176720978010) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 8707691939896383438856) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92484965266054652776169490) (lf 1135002771930906670) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 189124053745688) (lf 1826879) (lf 189124053745688) (lf 189124053745688)) (node (lf 8255332411) (lf 8707854076080038838292) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268876947) (lf 113263120769102) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487979) (lf 1638452) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 945860935041040404) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 127558113624156) (lf 2023615) (lf 2023615))) (node (node (lf 14832607373) (lf 1080943082922737680) (lf 14832607373) (lf 14832607373)) (node (lf 1459221259950268482) (lf 1135009369000869946) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16040943819) (lf 909828286174543928) (lf 16040943819) (lf 16040943819)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 3154468875) (lf 8265006119719660945432) (lf 3154468875) (lf 3154468875)) (node (lf 131405532717255) (lf 16643981388) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 120955675049996) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956871) (lf 109962102767640) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286613) (lf 963880283097710638) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 909801897895477256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 111062083518506) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 13825761358) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 15033172020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 12819300408) (lf 16443613413) (lf 16443613413)) (node (lf 17249050873) (lf 7453331383668640809016) (lf 17249050873) (lf 17249050873))) (node (node (lf 778255) (lf 1135017066924834832) (lf 778255) (lf 778255)) (node (lf 12027736550504384708614) (lf 1135017070146060352) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091621) (lf 990899676537126980) (lf 139104396091621) (lf 139104396091621)) (lf 3424565))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 164933992415274) (lf 1080947480969445400) (lf 164933992415274) (lf 164933992415274)) (node (lf 1728595) (lf 138552290541646) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7748515293456293724172) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956877) (lf 131952334995508) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 123156980039726) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353243) (lf 846753702135431180) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 108863999754296) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828750302635278484) (lf 16913031292) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16980123837) (lf 109963377213494) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 14765514844) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 7453367414664683094076) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 8265105194513416765456) (lf 1318945) (lf 1318945)) (node (lf 13490512009) (lf 138551351017536) (lf 13490512009) (lf 13490512009)) (node (lf 16175194287) (lf 1062972121162809418) (lf 16175194287) (lf 16175194287)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 83567984410648) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 1008919579651211342) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177961) (lf 93467615510536) (lf 16175177961) (lf 16175177961))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 16174669969) (lf 9150593950447406153752) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553951430) (lf 138554572243056) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 111060607123476) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 927847087293972544) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 1135009369000722484) (lf 12953526455) (lf 12953526455)) (node (lf 876647) (lf 747678908379611156) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 134153572876356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12684845197) (lf 900815592649768976) (lf 12684845197) (lf 12684845197)) (node (lf 12953526433) (lf 9298276005921082507318) (lf 12953526433) (lf 12953526433)) (node (lf 16712016073) (lf 1004406082942500914) (lf 16712016073) (lf 16712016073)) (node (lf 3293461) (lf 8707854105766852788298) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 4630585349) (lf 4630585349)) (node (lf 1368201) (lf 9297978751853001097240) (lf 1368201) (lf 1368201)) (node (lf 12249124504285601153036) (lf 1117024662405972080) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880275) (lf 9003074032256896827400) (lf 16577880275) (lf 16577880275))) (node (node (lf 5167521805) (lf 10939924496) (lf 5167521805) (lf 5167521805)) (node (lf 133603213631667) (lf 9150404811357684154414) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398212635) (lf 666607518017028104) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 103365233573926) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 119860190535770) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 131954818023476) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 1004423673115541524) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 134155988795496) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990895282853200012) (lf 9150404794865009737744) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 11953940561512599404548) (lf 123157785346106) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772246187) (lf 1004410481660166204) (lf 15772246187) (lf 15772246187)) (lf 3457325))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (node (lf 129204361715851) (lf 109961363947544) (lf 129204361715851) (lf 129204361715851)) (node (lf 13893181585) (lf 1008926169741606988) (lf 13893181585) (lf 13893181585)) (node (lf 1135043461982863588) (lf 6789167508031340363788) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 1008889885857439768) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966136882) (lf 927837185985052718) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956382669815962) (lf 990866691188293640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 129753781469226) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677893641) (lf 1135020366734786638) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311931) (lf 1008923970718318644) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 13154902084) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 8707709980683172020280) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 1116971880478769168) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 1008911876090331200) (lf 113812943986823) (lf 113812943986823)) (node (lf 138554573168874) (lf 1099000917779185732) (lf 138554573168874) (lf 138554573168874)) (lf 3211577))) (node (node (node (lf 1188963496839159812) (lf 3482023) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1433647) (lf 8265069170114444247064) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 9298140911126400680014) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 7453376395475658784780) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 12215148598) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8265105211006091182126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 891817738975625228) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 127555697705016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269787) (lf 1117015863829921888) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 12214435894) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 15570108511) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326211) (lf 8707773033276978577468) (lf 3326211) (lf 3326211))) (node (node (lf 4362346513) (lf 9298275985030361579536) (lf 4362346513) (lf 4362346513)) (node (lf 128106595131529) (lf 9298140903429819285568) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 1044950569250971730) (lf 16040911023) (lf 16040911023)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1008889885857579032) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 15034024032) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952553) (lf 107761266884616) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 16174817425) (lf 9298275989428408090648) (lf 16174817425) (lf 16174817425)) (node (lf 9076798001593970114710) (lf 9298167937122211463254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 129752305074196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161436819) (lf 981890282822516800) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 963875879145439284) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 828743701672427540) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 134153707094086) (lf 2105567) (lf 2105567))) (node (node (lf 12684894357) (lf 9150368766067990708240) (lf 12684894357) (lf 12684894357)) (node (lf 581699) (lf 9298023806540972556346) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1004418177570586674) (lf 7315742763) (lf 7315742763)) (lf 3473695))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 15637733513) (lf 8264979098121896673304) (lf 15637733513) (lf 15637733513)) (node (lf 12322848423038629232654) (lf 981897974504865868) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16309182643) (lf 93467883945996) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174300680324) (lf 1080953530431176720) (lf 79174300680324) (lf 79174300680324)) (node (lf 1089973376418857106) (lf 105564793733166) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439179) (lf 747672311309844488) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 115459861659686) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893331) (lf 622627) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 123151745384500) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 1099000914557960212) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 6936777505910978658346) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 8265006115321614434320) (lf 270359) (lf 270359)) (node (lf 1026930679425286276) (lf 9150593969139103825978) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194667) (lf 1044940129527726140) (lf 7584194667) (lf 7584194667)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 981894680130830360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101141137) (lf 1117024657037197388) (lf 15101141137) (lf 15101141137)) (node (lf 138554908754148) (lf 7453313345080875483148) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7600842263877932630150) (lf 11678277678) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 1116988373153185838) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 860268902083624972) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245789) (lf 107764085456946) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84122774184073) (lf 14631329882) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 900825490804703286) (lf 4362575925) (lf 4362575925)) (node (lf 6912794663) (lf 13288333382) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 8707746009480191049784) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 9298086833846011674640) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 113262583201856) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211051) (lf 1044943972181205062) (lf 7584211051) (lf 7584211051)) (lf 3522875))) (node (node (node (lf 110511187370119) (lf 3178869) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452199) (lf 119856968712216) (lf 11745452199) (lf 11745452199)) (node (lf 981902380672499858) (lf 123159664394326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147497) (lf 8707773006888699510796) (lf 8121147497) (lf 8121147497))) (node (node (lf 1319057) (lf 1080963977066709046) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 109963377033268) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 945860934504169484) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 108864268189756) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269907) (lf 1135043456478969976) (lf 1269907) (lf 1269907)) (node (lf 1564855) (lf 9150512902146787754038) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098150) (lf 15839518828) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293449) (lf 9003074060844199149628) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 900815593186639896) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 9298239982621621616704) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242088) (lf 1099000918718709842) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 7084369463003828371480) (lf 12282355879) (lf 12282355879)) (node (lf 51132458688525) (lf 981902379933450326) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 120955406614536) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 734170311808974864) (lf 13624270987) (lf 13624270987)) (node (lf 30240126951443) (lf 927837185984856110) (lf 30240126951443) (lf 30240126951443)) (node (lf 8120967193) (lf 9150666047623862812768) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410180968632) (lf 8117450179329202356244) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1243022086067363858) (lf 1135012670153392192) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 136902151184537) (lf 1116998268757737524) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876131) (lf 891817739512496148) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 134153975529546) (lf 2056415) (lf 2056415))) (node (node (lf 14832607393) (lf 864770297587728400) (lf 14832607393) (lf 14832607393)) (node (lf 1630403) (lf 1117002671233892410) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1099000916571226162) (lf 16040960235) (lf 16040960235)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (node (lf 15637880969) (lf 864774696439644184) (lf 15637880969) (lf 15637880969)) (node (lf 16040714443) (lf 14362001484) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867061) (lf 107761535320076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 783709902542848024) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 9298023799943902789678) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733373595) (lf 1004403881100640264) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 101166478721066) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 119857706909772) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 1008919572671742004) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 11409285162) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 8707908131370195288106) (lf 8658034753) (lf 8658034753))) (node (node (lf 221199) (lf 963880281084444688) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 981894682815184960) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584194637) (lf 909834883244310596) (lf 7584194637) (lf 7584194637)) (lf 3195187))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365931) (lf 927825091357147160) (lf 7315365931) (lf 7315365931)) (node (lf 131955221397648) (lf 119860592590926) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986667575) (lf 7453331359479384997900) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 105564055535668) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957927) (lf 9150512897748741242926) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846489067610) (lf 14966423564) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067049149) (lf 129754318340146) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101715631349909) (lf 16107462768) (lf 101715631349909) (lf 101715631349909)) (node (lf 11658900736126696767540) (lf 8265006136212335362102) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15638257831) (lf 14966931530) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 8707809059874974351416) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 131951059927056) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 119859653066816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 990902975072010314) (lf 7449731119) (lf 7449731119)) (lf 3408193))) (node (node (node (lf 13490004101) (lf 3342709) (lf 13490004101) (lf 13490004101)) (node (lf 16040452263) (lf 138548666662936) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 123159932829786) (lf 1761367) (lf 1761367)) (node (lf 8121131065) (lf 9003074034455920082956) (lf 8121131065) (lf 8121131065))) (node (node (lf 5570224147) (lf 102265520750650) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558553) (lf 1008906378532012084) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 990868890211549196) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 127555966140476) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550627475) (lf 7084234350616960499728) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 131953610063926) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016103) (lf 882796792805621798) (lf 16712016103) (lf 16712016103)) (node (lf 3408145) (lf 8117477227315245695044) (lf 3408145) (lf 3408145))) (node (node (lf 12953329817) (lf 7895990173451506008088) (lf 12953329817) (lf 12953329817)) (node (lf 99739700883462732043010058) (lf 117661166649420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723048) (lf 1062977062656868447) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p32318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41163a686faa08717741b880bf04e5410639a86a30b76135c36785fd207f2234447886887071cdc1b581f306b60e0a81ec5dd0b7a17f281dc739070140e627787410a0540de31080fb02420aa43de878aa06b403c3a3872ea0670e7c27e84fb07bd40c634586930e5d40be0a781208f7b221c3de502d8b7a16fc62a502b9e1a14ec787416d8a62192c2e4416982d207340b65029822e11f216dc36f05b5409e3ba87eca04b126c5304ff986d63fe21d5c02f0755408e1cf805701aa0f7a810c49b14fd407e04d840ea03b05f40bc840ea0371f7480cc8970f61405e0ff9015827a05aa809c5ff20233fdc409500f8d5a1aac298500d8b4e17ca805c09b0821402635784e70df5401e04d8412a00b15042d185cca00713bc0f98ff90a063fee3f2884b909a212a7fcc1f307093fc601e8065004d3fb609d81ff062205aa7f3c6a902ea0caa7f2c3750d723f362f0872e9f8b13e41ba86bb0e5d0ede02083b6836718dc08b82b4836306c40e581b29e230b1407d81229e0b155c02583c69d8f07f40b5477591121dd2758c0f3016d1a7e358872e8d371a7c389869a90c71d2437a485b81b201a2401cff30fd51fe601b80ed016d1fde0fa81668fb3220443147cf8d8a191a3e0c671028e0bc23d3c803110e1faa3d2c15d02ae07923d1c53f006a0eba1ddc52d0a360eea3d0c6350d760ada3b6c0fd02451d9e338814709251d8e343868d0e5d1d7e01f83b686bf1abc265430d874216bc0528410855714dc3ba87770ec61db443c885f0c8a14442ba4007800e00143d042a7813209dc12b40658212041c0f24009817203640608065017e00243fb82a7073a00a405b809901360aac1dd802d0a6615242a58e971d9e3c7479881a1034616747808f290cf61b1c18687f91de208b475d42ab9fa215142a48f2c854f1fdc017802d0052001c00280031aa6353c7458f0d0c2a02dc2e78189032a06840d1809901361afc0f28ef51d863c1c2ce8ec71e163c442e685210a4e16842cf87cf0dc21cbc75882eb1f6208b476b8ee505760c9c7e287a504961d8c3d187a710b61d7c3b387d90f820d7c15582a70a1a0c042ba4eb1805e353c0308eb1050a3f9414c8f0504820c74187880b891a19ca3e7c615005e3b0c77a85cf0d7e3c3c40585370f9d3c4601785330a8e3c3c7888eb10f9f0c341168ee4861b19f416480070006192441188790ebe1d8c3d187cf04960d341864f118cf61fe2763c6150b9e00bc6a78d530a82173429085a10b3e3b1c370872f0d0e164411883e51d623f947824ec78a8208c4405c6150b9e17342d0859f0df21c643a6828505311fe62a98ff10aea1e6e7f6879a8fef00bc01580291f9238fc725839d0a920edc7e583e11c9a390429b867b0aa23f9c7f04009818203644058ffb1ff23b1c29a802d005202dc04d8e8f1e223a342a88fe10fee1fe43af876310b220142b985bf00113c461ce8fcc9d8f3fec7fc8029016e068c0d08099013600a47e583b507c23c44763500189fa17c42244ec79d8e40040044f118a6a200c402875f0ec6216443b87f91fc23c4478b86c30cf63f6a800cec7083a3bf47ffc25f1d953b1e763825f1df13ff6755825f1d5d0ed61ce83b49ff700b40148ff91ff63f3c74a4ffb9ff200a41ce80b70342026437f854507751bfe77f825f1d991bf637e87110dfd3ec610a8fb09ff300bc0168e8b005202dc0d080991faf3bd412f8ec2801300240018fd68f43188415447718ee21e827f2c009000e00042ab821b078a1e7c3ffc8410ffd202e060802f005600a471f839d1fca202c7264fe59f9214d4015802f1fca38fa7fbc89710cd3fd644388029fe71d7c3fb4ff1800e00042a9821a9fdf1fdc7f6c88710b1204643788109fd7221c3d14fe98a920eea7f3c7ff0aea1db442f4fe580523f943af867b1fcd3f96015802f1c7e0e7401487f71fc23f927f3c859073a15d42a88fe5876a0f847204fe3827a0792411c85910ee3f6a3b4c76910453f8600480011fbf15441e24fdd8ec6216a7edc5750a2219027ecc7630ff13f5e2ca84009fab201c44088209fa70e741dc4fd1873a0eea7e6c3e107693f26017802b00523f2471f8fcd1c911e76444879c9f9f15147e6c39d07d60eda7e5c39d1017152c1dd47bf8eda202a3d2c7bf0f4a001c00280030556144c1254fc99c7e15147244fc7910e1e6a7e2c5110a1e001c00280030556092c3e088810f4d3f0e2a985749f83038c7dfc8490f0721bc3c145d38282051401345cf8ba614642e74fbd828604fc0134fbb827204dc0134b638d5e05f42654a4b817e03820e2c1c5037e1a9419686cf0fa2225c4454a2d86d60e0a32cc10b0569194e32c851b0ca5287e5168a4b06120bf450f4a4b945a2d8c17d8a4a945b0c1c17c830514593ee6108828104a53ede1ab8fb586a22e4a7d9c9e113ba12644ec4fb1821618b415a4faf839a07540d74fad9f5a3d5420d8f5a9f5b107c2128f52989b29a4629849b18993eae0fa813b02d53ea60bc817d08253e9e7d38f5d084e3d4a7d3c42108363d5a7d0c4271ecd3e7e0e781d7035d3e767ce8f9f1f423c0a7d2c68302aa29a27cecf9d05920aec7704fa38e321c440bd83429f430afc76a4f9f9dc63e7677982c31da53e6e02a805903c93e6601f83ba87530e541d44f979f2e3e640158e309f3338247cbc02d006238027cac1f30701) (ReplayFast.packedGroup 6 0x429e28190a5909621c284bcfdf01c141fe2ef8274a0fb1da43f8505b83ba05aa827c6cf10ca2112825d0a1207b3efc070503b8fe61e527e0c1f1015e3f042815037809a013c0f2502f8ed61e52429c1c910a5400e06f85fd1fbf1e1c4394fdb8a7e425a7e6c3cb09293e5606080e09f0f045c31b82b69e23084483f4b1f874241f257ac3a115e905b62a3816c913b14dc7ed489b841e40da44cc0831d8d208e29b8822912f00b481748958e6a40f2447c36b200522362108f86911300bc58f48878d5a3f32441c37120b522061b5903a90f70e5482743ab872a0eaa43ac035209521be1cb8fde909b00d478842a784260a9a1c2c36b070909ce1b8827284970834125440587321012420c1ef1495140e277850287830e5c1e043c7872e0f1a16ec36f05b90876105821c8437082c10d427586e209d2138c37104e110061cc840090730dac7ca438186d60e021bfc36b06fd0df61b5837c8fd300d41d443a7872a0e9a1d7c395075d11be1cd846e87870e5c1e143c5872e0f121e4c397079111ae1cd846a88e70e6c239446d873611b2258c4f1096112d627884b4887313d421c41058fd204123f3c7e90fcd1f5e3f487d68f9b1fa43e647bb8fd21eea3c3c7e90f0d072642681c89033213440c47db909a20e23c2c84d0f0900363ed800c8ef71f6c3bd47798fb61de23b5c8410ed521b6437886c902f21bc40b47b790de1eda3d7c86f0f5d189644186248f8f220c3e34865911e223241bc88f106d203e447880e8fa7223c3e947ad911e1eb2428c89710a11dbe44b876e906b225c41a4827912e209a409c89710251f4644b87d08f93225c3e4485790ca21ea41fc865107d20c64328830907b220441e48079102201a417c889105d1e6644387988ebb221c3ae481d910e2072387c8990e1d215644e870e90a7226c3874851912a1c3a312c8750c49145642985148f33214428a479790ae14523cac8550a2907263cc81c88f271e5c0e447898f2a07223b7c793039104163c48104801b1dbc006476b8ed600323b2c76500191d863b0800c8ebb1d7400650a380823f42195c36d06550cb61b6832c896713c4259448789e6121a21bc4f5086d10d627a8434887713d421d43ff87320ffa201c39908050ff61cc83fc88e30e6c2385095842642527f4c39d1fd10d7e27c835ea1130dd484443b9873a0ee2833c37320cd41de27b90769f330e747cc505589f64152834c37520d141ce1d19072a14307c481c4ff98e8a3fe280ec3a12039407e1d0901ea05318dc81450078742401a3d1c3950f451e8610a87a09fcf0db47f3500b8742402a782c3971e090eee01f83ba876f0e741db475f873a1d7a5b1c4e716c50a161bc8284889313f422442538426094a12bc21304ad09561098254898f13e426343b3873a0eca20ac3a10829103e1d0840e881b0e842064659842a1962177c37705dd0bce1bb82f285eb0ddc17a4475874611d21a3c375068d0d061ba8340867f0dd419f422b842208aa12cc21304b13ee604e8fb88563085415842b5842a0ad223ec3a308f911de1d1847687bb0e7c1ee449789f6125a24ac4fb0929124e27d849285db0ddc17642f186ee0bc215cc21505710ace10a82b2856f085415b425b8426096a1efc39f07bd0f6e1cf83da87af0e7c1eb43d9873e0f62208c3a10821104e1d0841288f70e8c23d448f89f6123a248c4fb09210e4e1b983928a1313dc28444cf89f2133a265c4f90995132627c84c8899b13e42664fa987423ea2847c39f211d423618c908ca0e30e8c8384e75842639d23b3c4fb0ecd06ce10a81b28f830ddc3e04fcf807e3f3a84fc0411f95427601a83aca137048c82483ac8f97220c3e5509982f606a284bc645075a1fcc43e509584f2027412b50938c2e21f22e3c5c50b8e14c21afc18506bd4246028805d07e5423e02e856907bd034606880cd004d0eb61ca83aca11b0ddc333813b05e1422e35784e70df111e61d18478a10304f484050898d620d021dcc03b077117862f185e10a61421e1bb813b05d939e620c84271cf14216389871b0de9420e1ca8035024241241d644798c6e11e2840c4fb0cda0f4424a4479822e11e283fc7491f9a41bc298507d87e610f41ef507b89ee08043a5850886870dd41a15079839607540b15077840214223d5c7db0f5541d683681f503aa06b2839c10d08f541c627c84fb08e941be2b385630e5d0aa610782a8a0db07d40b1506b8746043423c50698d620d0a7e6c7491f99419e3a68392a0cb0e8c23c50638aa20124830c57520bf01ac82ec85f0eef21043bb4ff784be098c76880991c991ec67fb87b0a0b702fc13a50598a2a08743b88856868b0dd41a24e7d86ea1ac41a24e7782f606ba73ac5af014a0962735c5390ae939a62f785eb0a61129e24084a69ccb0fcc22183de9607127424d8c2a9437286c5818e69083239f2581ca1b1606105c7354b1f8a720eb2581c41d14352bd621f8414943739dc73a84231cc9282650f8a0914362bd41858b0294370bfc1818b1e9413287c50d8a090602282a82bc71b0e221a7282ac13d0925414e1ba86290c5a0d1a7c3c41f08363e1a828c1cb03aa0592827c53d075d1fce42087f28f1f072c0ea816a8c2f21043c746098c2e1824397504d8de2194a825c395084a1e8c78890498fea1e463ed87908d7b148429186bca08f0dcc3ac82070725)) (q (ReplayFast.packedGroup 6 0x2cd2056c0ad1a71485684988969beb0f1c288846e9b1311bc67bc7690ff933be024806b0ee63fcc2a88cb9078e12046fa4cd7893a127c4f349e993d2262424d89ec997314dc33d9062995713d406181c8815b484c0ef837503a20ddc39383791fa20ecc0078011002600a4020803b007e08ac290852304b6485c208844f092a059483280ad19ae33dc6778cab029e120453a40ad8e4e077c24a8d551a120e5c056808f242a32c2056c39720ca32e46c49215090202b44ec521799b6356c1cc80911a1232c46aa921580920dd41bb82b91a7a350c10680fb0eba053c3b9806aa4270ddc1bc92118ad20174115520f8b161a52906c521003208aa905c5a3200d48261bc83730c2a03cc14c520782aa01aa902c5452145480e21e830ca403120463d51ff8aa20f028fec4b7200d47ee02983dca3f3024c2ce8402a3ef183c2e751f58a9647ce1f683b8a3e319ec32251ef8a963e62554caa9060627d28f6c3eb076547ae315864ea3d315141d951e786ea0ddc08b8637057147962d185c8a3c72fd41818b60a3c3186414c47c386ea0de48ea42a98c4203ec8f082a90f861ef430b887702420c2c32251e186020bfc09090930c89477e31682b2a3bb1bcc0d551db8dda194a8ecc62b0dda195a8ebc37506e60da28eac09904a5474e33a8322a3a31c64393854b0d29473e33d8b4aa39b15448e5c049078d47262a583b8a38f021c0b551c586f20dcc14c51c38fe60eb28e0c55d07b946fe311810308dd46f6086812aa3771c64393869ca36f2bdc50682ff16210fbe1f791b6a3731bbc1b451b78a8a0ee28dac62b20e546ce2ee85fca3630d6444051af869e04d432f829d05f20b6c44087c90fb946b63a190d783de435a880c63522011b3e35286cea357080409e850923531c4c24a51478ada451c1f951a78b4a1722881c0c32205469609e8164a34706fc07051a1808e00bc035919fa04e0ea28cec1870d76132a8cdc7510d31466606280c7004d465e3a8918ea32b42dc1c251938d4a0caa8c8c66f05e9463e0fd8508a31b07c4891502d8cbe04d416e4c9b893e126c64d4ff18bb617f27c9c09904263fc27b2d02d194217046284f639eca3d8c33f8f929ecb19ec3418f64a317127463b518994b22c0e5818c20a30f16f43695185828e125a8c1c6a3209d30968c18c25093e29528c1c499093629727c7c17703513dfe50d888d1efe109c7c74115893e3132088c115022207928c0c5bf152945fe0d78e7702f209628bec3ed226545ee0f583590e720c141c050ef8e721a8c26b90eea2f30dd40bd81e4a2ef05ec1a250b3848a42ca8bac21f0509452e09a914aa2e70d34868c24521a145c60cb8064a2df45547ce50b3853a3cda196c1f3048a0d34354817521660cb43e987dea2db02648b6513da27a0eba85ad0b504d545b62d2825690370d9440d516b83e642ca834c17b20d145a63168654a2cf075c84a8344a2cb1aa48a2511390a2444a7dfcfbf01bd458e1ee8448a2431d040f891208f271e4c06f515ba2b606041585161808e08728adc1b322b60aca8afc5ad04b1457635186cea2b718d42655159807202228abc13f05d9425e05f90971129205e40b88489fcf0a747f3514f826a453a8aac10b0561454e0a38494a2a304f424a514f89e60db432f829d05b645363e6885495bf030405f8ade838b09140e2504f8e6e413a8a2c24520864514196514b8cbe0b6a8a4c1850999451e03080e0a28b1f4c3d950a98b7a42a28a1c36d0fa21dbc195812d05360bc28a0cfdd0a2944fe3e382ce82e305c4195513d8aea44ee7ee87eca2731c8437d5137807e3fa289ac039206e009a899c03b076944c62b283dca25f04ec0b3512d82fa13940d7512b8a32149c32a50d384ae094c2d790d2a2530a542e751278a86195241bc837108944963ed84b486230c4482351238182037a890c5db0182400a88fc5bb21e944764258502a2371ec42fe511982ee05e4013511782fa06ba88ac62b20d51e4e3c18792902b20dc40a511390ce17f2888c31b208d43ee3ac8508903705ec73e47878bba02fc40d88130f0e1eec43390faa21f177405f8843109240643c1886d21f7410c87d80dea21b1c4c38d86faa2171ce41ad90e8a213204c21c51078cd21cba882c3f72207177c21c51018c621cba87fc5df04e543f60fc8e76a1f709842fe50f98d720d1287bc6af09c61bea87ac0bf0bba400a879c0bf01bd3f8e27d8fe2a1e31ce4877ca2d21db1b3c875c8650fbd43a60f780af21ad439e0948127004d42c60f990b0a1cb00fc1da50e3a0321df2870c6a907ee12d286fcfbd05e54376061843a9fbf3f7c06f50db8d76133a857c5db215d436605f90d7945a42dc06f50d590e617f2869c187099943460ba86a90659433e15682eca19b073c0ee8164a19704ec17950c98e6e13642e0904fa09e140a863c549076543160be84cca18706fc860c5db087142fe2b483dca1731a8c25a48338f2220ca854c73521724282445c6a5112a1774122886720321f448548272838b1a9436781c5111642f680c82728c03061c35d84cc8bf7180438185faa1732114424886510da42e285dc743145942e636787070bf942de3c287e484db28b413690b58f5e1f8a859c745145942c63a28a2d1ff73fec28150af818210e281ec0c1207942b643685fea1571abc26648738fce21ca854c1bf0659) (ReplayFast.packedGroup 6 0x493c76d47cf90fa41623cbc61f1dbe0b143cb887d23e11e5e07e92548edb0b343b687ce8b6b145c299861f01fa146c28c839b24ae0b3416582b5056e4964400882510c211bc238847f09520f74209925b0aa201241e2857312522ff41fb87970b6a3c7292dcef71e2a0cbc762c2611d89496616a877122c2496416f8ef11dc609841978ebea4b33aec1308eaf065e3aaa92bc76d0a66416630f91f08243416409052558c2e225a82cc39b0c3e416459351618aa6458282cc2cd05960ad415b8e4b1c7a38ec16a82df065e38d471b820b0aa6011c2cb905882430484929c2c51c71048630f80fd029e04843c5878d103a1dd4237847f07ba4504720486f90de3932928c5510ae921be7988e25002221ba927c42117f921be07e851917fa108478f84130822491c25484331e2e1204024886f19ee11b2926c4210801492e2dd8c188f23146c28b80290026003c74a8467249a0f7423f876724963cbc07e861f08de20943c88121058a0ad476e524d9e2612042338c13092204f4529924b829e3882924c427075d46163389184a48f146428b843d07b6006420852458c5612dc83951d982ca08fc0b3509b8c1e40126bcc6ed1acf151c32b4d43829e01aa69ec5470b461742684c54723b122163f3888499b719d42ba425b84b634246a58d4306ee0dcc66d8d3d053a0d2c5ae4d3d9a960dd41b983571725336e66d825b1a12352c6a183750f8634f41938b0a9ab71cfc1c24d0984b6350c6a78d5b1a8e336c68480fb1ace35e4162909a9acf00d407d837506e60da46b387f50f22047411c814f1961359e37886ef1ace35cc920c42310f5426e29f80352135479e3f883ac9b1710f404d84b7081d34260d08d089ac314646c54d5b9a86336c6ad8d091ac20aec0d08d4a9ac3022c16b837715f5356e6a1808b05ae0ddc15e8afa975b1dc43fa4a338026007c758425ba482336c8f3837506ee0de41b982b122aa0acc07c801f0a4e18b412d8d3d14660da46b0872106ea1cb438c8379034e2d8c6b386f52416356c2558bad048a2b92921c3e50b2128ce6bc8d611a9e342401a861d1a960b349218a331a2a35ca921c6bf0c8e1db63b6887c946700d416687cf146621f2920d2410a7e353a920c37506ee477c6bc523f803202da91ed07d08dd48ee00f8013016d487e2a0921e8f9f187c3e7523986ea0ddc8aa523786020c2c4f94d158a36345291ac08b042e0902919c6190b211db630b876ca46303cc8e2522f8956100a916c06920ba15ca915c6830ae948a62a885729a7318ac832408b9a7208c4045522796ae0c0c5e252259a86479c6b05223a04e0eb2910c02f075a409c034521f8c1a1642906c3c708fe4192531c255241a094a045c08b14c648766b685391a9d298e0458a631a711e263e58788a42714842e44de38a8e378a8e9c5170a4217328dcd1b30f62220a68fc5a32015345629385d09987151c376864e94c7298c68a87190e4e46e466191d30d3a353c0ef81d10466347c0b251d394c634546a791b92426474c1198d1f196234241f9814f1419474e5318d15237246ec661c37706e6330c8e7ca090646351a661cd151696353c6b68cc31a86052c8e78d091a3e1a0c6a351cf81f6420a8dccd6d1af2473c38c8727045a1a5a8a0c04900d537b633e8b4a9bc717246c5c5270ca134566a78cc324260ddc1b98d551a8634546a38233196200bc0248d8b1af218841618d4b23ae1afc1d687f50fe21de442b806b0c8236660a591d29b17330c6a18d151a8e347c68482c11a96349e37791d69a3f484c6aa8233196201240178d6d0aa2077c3938495075a1fac7f983c7090244546b04d1586ea0dcc15f82bb1af246e46a54d11801e006c0954ccb8dde195a531ca63199533be024814d00d5332e6a18cc386ea0ddc1bc82b30562148c5b8c01b0455298e5318d6c966b026412d4a6394c608bc6584a63a42635546a78d7314c62cd46ad4a63805e15440248419075e1fac3fa87ed1fe61de45314b35805e15440248397041e2cd469e859716e2217c3ca85750c3a188c6b08cc3075e1fac3fa8ff30ef20f1c24e806a99870ddc1bc8423084e359c66d84b7013611ec209801b0a4208aa5b8c02f23852cd61ba83790b5e029412d4a639fba0f1c035849d0ae9022e69c921306ee0de404585170a66146428d85450a96152411580450032006c6bc837506ee0ae46a1820f0c4235b46aa867b06ea0de412d85510aea34f442c8551072e3fcc3cc886f0b3a165c21984111bc502b68a08574811734e4056808b0e4e484c0ef849506ee0de47e8800f002600ec1158cc30a4641946658481187d045690c8c4b022a298a519c6170245022e0568d3901162cd24fcca69119334445ba408ba1460ecc1f592131192022c8f389f9029e35548f3837506ee12046f691df19dd27e669384811a3d022e04588c9805a3422045d21307660fac0308b711aaa120423f808b14c205541168d14811701241cb837506f2053c51989f9119201ac3ba921d1b3203ec3b082450116094c6c5521d997235e46b0862b20ca486e0098fd0a43311fc6268499093a299290bc5210821344617f830317a52e8e115800f1fa12cd669c806116e20dd41bb8379166a3f4400780130456148c15c4b7183be07448518164966b0ddc05687271a72484c0ef849516e20dd45d18a63029e3f440208d11053a))) (q (q (ReplayFast.packedGroup 6 0x47bc9554cef805a33ba340c4fb09fa1a026cfc6ef0b951f661f38d9e8f1b1dd43c645c38fde1f642e15201a4e63432814c08108b937de7e387729be700f4095421b808e15d43cd821a8f7713ec27e87ba9bd3026412b42a78b4a0a9a665c5471995376e6a08cde9b3f13ec27e92669b2f1de44004b4f882e4932509ca13169e285a509c499093e284a66dc7ed1fba336a6c0c5470ca9350627b84fd0c2a34de07984609a6b13dc27e92b49a570ad41a34d258c2a173a14bc29724da35dc14b92a11a3b09846a04cd5a27639aa320c299045a0a121f1c3e31ab10fee0b0812a852f19046bb8263052e0fec654c1a51a99190614b83fb254e32a40d28d1d24e635946b892a719aa353412e8d411a4a0eb46be87f10c3e215c33d864506ba1902692c5a50e3e076c37685470b32172c1a1828b04a934769538d5299ab14e46a94ca98066354a626c5a504b12c0e07a845c8f77154c2a886819a76423c6ac45998c5a35e214bc3fb1a4a0a5c68e80331ae214e420d83af0fde1f643fa877b012202a427b84f909fa13ac93486bf1a6a02c42ca8df30b850a5e26880a90b360a5c21092691a690a5e0f081d3052e0fb40b285988b3713dc27c92bb257d16666b8871709ee13ec3928d370d2a19ec626429789ee13f422d845d1806185469a82971772098c85844698eba11a43cc43fb8152074c0ed81ab1a5635ac1fd85990b36107c38b87250d2a311a2cdcd6b1a560fec2cc927309ee13ec27c8df70cf635c22cccd711bd2166c33d85988b371c5c39286948b3349cc6ee8c1b09f60f849008dd28ae31b0c62443fb9ad634ac6b887170e4a1a541fd8dc11b9e19ec2b884ab24e637122b8c4f9190511f625784ad10a50fee3928d2b0e2e1a546b58d7107f619ec0198539251a1fb47ee925508f90fee6b883fb0aa6154491743fb9ae200cc29c928d0fd63fd46f485710fda3f743fa87791fe60e5439287170d2a13ec27c847d0d0219dc3418dad24ea365c2918599074640a41de8d9f041e1e641fd8d810b362c0c119914119a9166e11983f287f70ef427b84f91e0a0f1424c849d07f62a1c613816107e516666548fc71ae213ec27684fd245e376c10587990b3a16642cd88550f760f5c81983e7008a33542b980692086086a93ac4f709f613e46fbcdf7095631fc24c8c74a4ab00cc29c84f709f214442a98551245e4a346418c890fe2135494a522f89f613f46c0908f1bb511f623e8de924e613e46fb84ab1905365e27d84f924ed15c627d84f90a26187491792771bed11f601985390e3e1c5c27b84f9251a1fc442b847d1906322426a864119221874310861f0df20d949628d9688fb14e427d84f9021a11f430e85270a36190435f86c30a7235dc93a85709be703642fa84609a5735c4695909f1ad6357c38f92c70a72495420f907101524b0c95c8df2a58f41c438f92551b894ae627b81d303b613e46208c4309aa4ae462452a3864205aa697c277045534ae6928d2f20e24a8c69552c3885200cc1d787eb1fea4b0a962c10b056d4b0e2ca922f1ac94b067f9881d08de11b428883f707814afe8f781d303b6427c0d452bd89ee13e495dc6f109d54ae637781ae878b012c2ab83c4a56f304c24d8c16a55700fc7f492aaa56b03cc22e52b398ca127462e52b188ba4abe14a845a8ecb1d944038470a317127c8c552ad80a640ca955c71f0e2e13dc27c84eb034e1bda1f1c4fb09fa014c1f183d8a553427c0d552a78a92428a952c41b075d49a60e981db24d206a2951c71f24a94a8627c84fd014a16bc20a529f82164a7631682b6a53713e427e840f081a004494cc5191fa14a5e21d87030a054a5642b8640a5270fdc5365291865e0da2947c4fb09f249ba946c425075d4a2e085812aa513424c3235287818643fa942d04902394a0e2519281905e1fb293fc7430bb607bc856d0ad070949f63a090a1214a17fa93dc74306fd42b685687e2a4f307cc3a286a309aa0d648d890eb0d992c0e33a84f709f6127c5814cfba4e633ea93bc10d08f949d62fa85ca969f12745a7527389f613e493850718c5641c2938c10d08ed49be1d19028a4db13e427e926b8b461032934c4f709f21bcc275526780a60f62932c74b09d2463a3f9c6bb030e0d123dec50b0759001e29f887710fa1ef43f98007075942fe02e90bea4c71d3c34e469f8e921a7a930c31505e5497e1d38cd7a27615ca4f4ccd713d14976025821aa45f024420f922e9c2338441628e08a4b715741ed52598a4e096292bc67b0c81495623384d1098e12ac20f8c40a49b12ac62051f18b4a174282cc5a50b993b6e30a85cc9253168c208486f94c2209624f8c42876319ec2b841218b5e104a080c03f007601042a5854907621514090408d87360404046875c8f9f05f4275479189d61db60be84ce824300443c881211c121db471847978aa6011c10d476d9d2e146474c876d1d1a491c9278e8e8edb187c5fe84211d1e104c20884a9086621843fe8769090211aa238c0910b2a4932090c51b0a3214cc01480130022003c07e886f0c3e04847118e010eda3854238881d10ee41641628e11056e0cbc2dac2611c1d11c623884a90826493c70d41218a3614cc28b81210b6a187c07e85330f2e209416292550f9d209628c8825103e3f645fe84211db6104421e84331db221862a880490789209623884a90826) (ReplayFast.packedGroup 6 0x169c21f840c86db0db432e82fd053a21543e687d7102f205c0dec1bd0655223650d8f7f111a10a42128f80a76b012c10e46cf8b761b3a9d9c4e521894ec67a28f4f08323d1a9d7c0c1017e2b729d6ce1126864d0476c53ab90ca1b229d2d3a5147926e608b847a933f138c37a4989933e26244dc830912fd262618283071311267e5a5899f061625ea996c04b26594ea601b808887ab0f5402f52e7a5ce305a578c49b15e12bbe24f849d15dd27a60a589e8a74f0f3c02f53a586122c428bdc71d0e4645ea546c5250a5617ca541c6550de926be4d793a515062a329d2c49f093a3252541c49915054e8e2b083dea74316ec8c1539f9d2e0b1476f539d8c5a0ad28f1ca2b060229225c6cb8d23c54e6e24e8c12a733454c6125323a6462c729cbc56107ad4e561028508a717145c9c5518986163042612cc2523114d4e9ab9352a7270c2c1838a0ca7230c1c5b6538f8e7e1d0c6174e659cca15841f94ac789322b1a9b1c54126c54e36395871d0e521c5496a9363271714642f953898e72328a9c3c5a708214e1604b809503c94e0e2d48256a7030a748a5537f8142079253ac49914e94df624f8be0a6f7084c10a8917263623f29bcc01907b54dde09682f4a6eb16a412a53738b7a16fc59d401d803a0f6a9b8c08102760c54763536f8a46149c2f9536d860a2d2a788c72b0e3a1ca439185e11e22084c10a936aa5db0d049768342a6d70bd40ea8346a6d3167c2e553678422085417753658b5237a29b1c5590b214d862cf85cca57317b495c535d828e4d748c252f99ede4be47b5535fa2a24bbc971535d8c6e0bd29adc13d01020c8476353598926123c0a283daa6af0e8c1cf848ea6ab163c34e53538ba612529a8c62b0ca94d3e0be81aaa69b035c0f2534b86ca1bda961c4952586123a870c09d04ad20568708815220945ee26781d5092d44fe89f87e09ff71d140f584d91ff645ea9a4c4e721894d1e0a382f4a68b1c543918694a6873a548a68f2ea68301248e68d9700d145361628edc86df0dbc32f914d20592e3618582ff17194cfe0fb8f6ca587050423d4775803e05e4961412f825e205a3b0c7750ec14cf614d8816898f1334263818120c94cee3a28ffb10710b763e582dc91032204875915ca673126c63c533780924c0c914533580ca0522999c49f17894cc61e585f2a65f0c347d3cfa71cb6395420c8e56a65b155c1e4487b883221ea995c14705e54ca600d8088a64f0d9437d525d8aae4972988c1132621327e088847a993300041d749af993e2a4c24d8c989337293c5dc830b180d25f64d7899b12f60bf44be499b86060c244cd49af935e2d2c17d8988a64b4c9418482fd14554c965c682fb15254c8e524830917e93c5e1628e829db33c5c74682c51db14c867868e4b08363c7298fcc450b7a312298ec5bd17a94c4e9898c8ca637061c1a352ffa5fe3c7478684171e514c66813806ea62f069c8c753158aa61e5c3cdc79b0ae538467088e24a62729ec24f8c86a6230cc415b52e7a5ce294a429c65d025e214a987c41907554c363cf87ff1e094c2e2108438a6131f843e5902ca60f01249105305805a385a981d05d00d14c0610f82f2a4c3087c93052ffa5fe3c2420e8f06a5ff10642118f18a4b700bc97f43e987d2014c92d52ff80d2409c1d552fd82f60d0a72fc3271e85397672f84191cb94bee97d8f07084238fa97dc4270832390a97cc41b1cc14bde04c80b69cff3e247c8841b1cfd4bd608782b4a5e707dc0d452f1887e402a977c05307b5335e66b83aea5db028412b42838506095208cc177023106d639c81b4a27b14e489e42a985960aa257ac5a715e94bae0199248a30713548c151b98bba46e28c3c735230d222e1aa888aa1b307bc86c489b858a226a969c53d25a54ad60f892b49b3f151c6cf52a580664a92974c53921391a7e1ba869ea51b00cc9464cab86e232aa973c49f183544160619104a1c305d487052e583de43ca930c13b24c144b60fd912ca5c7080480a4889872a222241cc74510712d8e27c8b62a5c3085410992df86d24b760bd8346a5b714e41d552d98a7e0eb296bc4b70825454e3389152a5ab15642ad872e902f197416d443b8a06205c21d52d388320e9a968c17d09954b3e02d83d8a59b07540e681aaa59715841ed52c98e561c8c27d8145092a4b1e02b81e4886f030421b52c3825606aa95fd101056d3db627e80cb03c93da60f981eb151d3d9e7b3842308323db27b3cf69083a3d9a168c29d05a14aee2d780a509ce104a95cc5e90a614ad605f8fbf2141223e3a2888ea55716f439a85fca1f703042ed843a840f081c87d52a9814612fc20952958132096293bc7150e3a1bd2892c7470d29224e26990a0836b135c351915d21de224c0da9124a4eb07e41c9523d86020bfc547521b88ee146c90d4ce5858a3512119cce50466074c0ed859b255134d614b811b035533968f78233a4ee15b493a8d0d24e61a046a98d3b077a34d42b682970d0234ec1cb8ce5046635146b292950902188c081923ca52b222465a52778d020ef42b69275052e343469d8fb105be339469ac22f07e53396392856d0e2e1a7460d86831a6a339293ad275045e34ea93ac681077a13dc27d856d07e64adc08d81d303c2059434083bd0ada0fcc52952698c5a1942933cd450582353292ac4811825493600083aca45f)) (q (ReplayFast.packedGroup 6 0x16fc2e08ca4a983298461f849d188d52fe294851d0b9152f629085190b2150a61099428a97716343a783170d3952e633382f0a96f44640d454b5810e05a2761cec31e19511e0328039025606343d2498783d607bc4c3481781361fe23eac48123991f262a0860f0b951f1639c85bd288e0492167c2fd053a1a9431f87c90f8a0b3a3e4c7c90fa2205a168c2d10fa952ce0be81fb09ca06b2a58c665091d06162ae83d6830306140c05479806e51e2a57c09f082152b609e94ab83ea0592a54c7ef09b9529ea4a948f099952963e089b90ecd528e2a385c8a943525429884070999527e314862b25a152760c386bb0685526e18f81ff072552663328fcca92f152c1d9548f8742151ca47524b983a492c5fe41818302009a876d0ed0701125e0ee8496a1b7061c86d54958d661adc298547d8a7e51f2a49c4f509de3182001c4f509e2000aa48d1ff1989523e2d185308c0f00cca3687a7075d1676303872e812713d427880930b3a1012a46c4f509e213cc2778c93079631b2a33c3fd28ce51daa45c74f2913199434a5487834634caa42c50f0ae9520e04d9481807a02da940c09b016d0ffe94083ac80071fec7f988070fd60ffc00183aea5034a04250546d89ea13c4a36547789e213bca3b547fa0fa0eb2a3ec3ad20fa51ee27884f30c3e11aaa3cc09b004d51de36184daa8eb13cc277814f094651a440e882ca8e700447e8547190621ff21fec4f509e216541fe51ff89ea13cc8ff546f9062128aa36c09107fd51ae01a83a920fa51a627884f301fa11b2a33cff51075519602483c29d8f1a0c2bc407180e23b1a201c5950805518e0158068a837030ca0d533b83e64ceaa30c64b0c9a4ae2a2fc3770cce1cba090c0a50241516602e94588af7160c2bd8530a8bb199434b545b802a008405b4f9b9f3608aaa2cc56907b5457e19b915e9d4f3a2c1628ed69d4b44041594c1b983a2c9c31f8c1a9d433a9c75084171d4918ce319862f0e5d515e6248b330c7e311aa2ac6290c4e1cbaa29c691209951460f7944f86b628b2a26c1ef069a28b283fc0c320fd512e2a08590a893198c3308530a88f1c1c365544589ca41da2c2c1ef0b09510e09d82010cce423418c8167253e466a865c319219546562c592628b0b465407042db853e0b6a2bec57d0b09510635786ab0e36449432692c307a2403a204c409089116162c2900ea87f1d1c37a5253a4a638c278bcf171d7947760fb91dd25e550f63259124a29f06ac054825a80df199424a406d85f2453a000c06f000201b2426c53f109a1884944543b8a2e146c9ac92c308f6006c1ed54398aca1cbaa1bc0c30f6150d696a8590950714642938a82a86741440d554318a923f4aa17cb630d5e445437a542d8ea21422a15c129024e0de406881e502f2439a541c6ad150550a61088284a84f39d41425401845a5002a12c1ef27b5508e02b83d8a8430c547d5541f86a60d645c9541d83de28b28a1c7dd062a450a3d8c5dd0bfa1ec413a541b8bbe440c86a8274a833465406f54178276058aa0ac62b08e9504e29185909f6b3ed41ab834d16153ed67da8b14803b149400e4b31a8262c441ad8b30a8270d5c1ae8bc6a823176c9ed540f8bb60492a06c0c12359484e28b9212a81701041da54098b561032a03c5a10b9506f63f087dd0f961f440de82daa80b0c6c0ff940386ce419aa00c22f02c54ffe11682f4a7fb160c2bd900ea7f74a1c88190d590321ee2119c2331ae104963a190d506fd047e0928005023d17de1fb85db0e6a16ec26b86a30bee21c43ed8819096a4fe60df8438a7ef1f3c97953f58e821cdc5fb53d1805a0eb2952c53925494bae29e92eaa79318149e853638b664f229aec60326c504be181812ea69319c49ae50dd8bbe4372141c5a905054cae01792d8a5e31abc9a450698ce24caa7c0c5a725e111f61b2906888d313c423e439b873611a2732cf811cc94b2e22192caa7e7315c628849f14cd462e53a918b19114fc69ef8f00a7df305c9f6cc1b0932304a761ce3f04c23b0a9efd3df04c6097c71b53dfa7be38f29f5c5590be54fa61e59152a6734ce464353e78a920ee241ec4db0fdf20f43f753e59c6a097475553d5a7aa38f2003c621000e191a9f0d3e11de14f8e00a8fd0a6734ce453d50a78e82429c2fe53d7a7ae4efa9f0cebf04c238ea9efc26104c63b022dac5b51c014f762b084430be54f6e9eb90baa7b34e2c9b053d790e64eda9eacef508363be21afc35f12514f4e12e8e0ea7a315249b053cf8a7e3cba759c04700923aca9e6c0fd21054f2e0a78cb8a78314f429c8f2ca663187c32352c9a662301a25dc3d725964f049e584bb259128961808a24888f111c80653199f7605aa1d5c3ab005e4c629e5d2cb2782006c23d4f338092011c7994fdb806a3f6a4dcc63713714f2629e902aa78f1f448b9537da6fa2f4a5adc30316b54f160f5830b277d4f0e1229286a737294c9cd8c1aa7831c8c2b09359272d48f60f981eb14b12b6e91e8adb061628a264fc72b0e52327a9dfc74307094ef6180830b1445429685285faa777084412053b997ca4df69be8a42a31731ec24d8a7c94eb462c53a8a78a76f1d0c2fe5331893e293a7c0c39f073a0fca5c4c42f101e211256dd23d17112ac62b0933095572b6c555938115610b463e382d09eff13642814a1b83aa07740538fba8faf) (q (ReplayFast.packedGroup 6 0x61c7314f718a3e14bc32b47018bd60a12369c73f0b091b4636987010da13dbe00b93fd0c113dae1b390449ecf0d0c19f8e7f8b5a37a273dc17b096a0d1431a8711056a0c3c93a45c383e6176c5b1450f8a1e170a73cc6050c225152739c365035939b601a8e6c9cdf198c2b54e6da50a0eb2733cb2d111e2c422bdc0170d6a1ae42bd4e63842a084c35d834696c71d0c8564967863e500a4b1c1f121e925863a7920e92bb1774a6d93b692af1d3caa845b58b6a388a4a9c71d0df125263a9874f053124f63a89354925b199c179491386c249d246cc3630531232e057918c91633eb472c47db8e361be23b0ce7f1cf23e0c2108e6c8b173d9c7b78f6b082e3dc2296c76100d514a60f593be8a3b3fbc92844b586c2558a258c359060e20e221ac38727e10e8e40c87db07ee4fe485c4023a756211200bc01700450e7688e8870802f005c1ce43a183ea06a40ea8166873f0c84a5a439d873e25742968499127a0e741cf84d10a3a14a41d184350b921bcc1d044358a5a24f430a839c87432d8c21a439fa4ca14b44968455297e24f41cec39d073e0e8c25a858b074210842588e66896b0e7c1d188b1096a106c73d84811ce112c62408e6287430e741cf83a1074612c22c5c4270832162a458c39d073e0e8c7c284811ef517de2ee90408b170e7c1d083a31cde1204739452d927a254c458858b12a64994aa08963297e0e7c9ab872307420e8c24881dd0892075438d84cf2a8214b428e8957129225844b3864f07ee17dc2dd867b1f21162e4a9858b1163552446595392a82258a2c5c455125910d61ce839f12c625744ab849b119624b4a4d891303e61d1421a858b07e6116422680610a0622c481e8948886b244c3a281f3125a258481c88431092204c41a878310da3de446c8949218610d246cc91303e6258481c88490f060e741cf953f089e236445885dd017e451c93e4f7987ee2524a9f844f11b222c48d9842125c912d61cf83a107463e342408f8a89633df42408f78886b12d42588707090210d2ab5c6670d3155a633f8fa6aacf076c39755658cce0bbaab1c17b067d11ce27984f108e55586006880d0809557e3c292e4a977199ca5d530f8a7a4c3aaaec8030759556e38d87110d31556625591f8a76b155c9da55578d2e555638d86f6aaa702bc06e55518b1a1a5aaa7c1f11f7f3efc28141c586aa0712aa6c5dd214d552e0f890a6a80707e4a015549873e0e8caa3c13d092155168a385feaa870804a1655418cca4d5aa9fc5f1073e0e8406a8448aa5307540e681ac9fff3bf47ff8f288047005ca948615004554a61ce83a1111a24f2011c51d0a520e741d095291279005e0798023002e02daa9ec755231d400606a9000aa770a2c12b5539893e2572a9bc58b291554d6872940b035544be18c912eaa6716ec853532183ea45e297dd2fb26414d3e0fa934eaa63151c2e642c3aa623a641618e84aa630b041668ee0aa5f1cbc2609500aa5b1b9c36d872eaa572cb424f8a0c925310f449455298b9a2232a93c7a5035554962b2866523f5548e7538f0e887707b421d55218b3e1684397443b8186177c21d534da70a4d32a8fc62b0cad54763a3869c9493045c3b34a2b9456292417f82fb1639546e0a09296aa3318ac23d5517813a027c2d855158e461c5434e53c1a7823c3429a8f0aa9af192c326853096c31d4ca6b4a4994320be45244b0183ea50ac0b34a2b960228ac1828b60aa2716b41a155118aca19941ef43fb80720feaa87ce9505823b72a86c5390aa6335aa85c53d074d5426777867b1de5541e0a383de948721ac52155058dda528a080c3b502020eca9a3c13d252f1994249503f8b4a4a52364c0c1252d17e6364903f0bf14b6e338934699ab335496d522b8aa648aa903c047240d403621f900c8ad315a411687c10455540e82e85748b5f02942d78256aa0318cc23d546fa8de1ff2a7fc09f0882103aa7ec5230a36164225ec4bd2811491e923843d1fa6003c008921707b553ee2a58656a9f31bc432b54f78c5653d625b847aa38f080409d8315238d432e33390caa9e742dc06e54f185fe4f5aa4dc753293553be28c85270cad53b6043808512f553ae2a291eca9d347bc0d44b0f961e0d3459054e78a4e11ea7a0c29d1e81441e27d9106a09f136482754e5a2020ae2a71c51b0b9153860a38671043e0bd2a6fc48d07bd06e623e83430d6a195a071cb8d1525037606e81b901c553760e881df02c920de281883709691b3e39a86ce99cb34346728d7ca67b14e491050a58a2e148c32b506786ba42a251ad0a5214121ae143886a859f0d4c167486b94c227f48338a7f05220a4c4c28a7b015e16f439a888b2366447c51a886b10ce06dc0f8817b06c21f2c80c8a792086411c12182f7061e0c7419f8a27267a29f2833d06705222612833c29320cd536e8089104a23b1d0488e54d982fa4bc427381ad290606ba833c36703f2419c53d94d9063a29f2a6cc73b050e27f42ee94d92086406443385fd0b7e2982a6cc243048a206c51a537f84a602749bf54d786265356333869c94d353549b68a68a9ab0c1c1858a0ea9a7168c20954d1947e2d6417d8b12a99f15fc2c38530a66b4cd40f254cd8a56147c2e854cb8a4a147c2c854c984c638ea5d3c35b069a2e9a9e7c539279d531e63e849d14fd06d61fb81b4a98b16fc2e08c8ea987) (ReplayFast.packedGroup 6 0x227c137851f002a0a6493294cd08aa3f4c49181c10692223427288a9121624bc8848926a853222c45254119116240a8a7c1d903a2453a9fecf3d02c94b1e2a18656a1d7016c96346cb8e6a18fc18386cb21d649ea81cc4d920714fe688c81aa9ce705ec7395109818207bc05790e907ee037c38191090ef94fd690584130b561bea9dbc1f520f206a246ac5db11a9157e10b906f0abe08ca168c2d11fcd4eae78182c51da94e9e0698026a6f707d40ea81a926ef02cc05a8f3c91031ce42e0835b1101412e0f8904aa6af123c8a9866905693e0e04d803f016e15242d18f82a633073c0269014a61b017c01343a389ae176c1d152e189b254ca95cc041237915e698693b48aef15e428585769a8700b46a1528d8ac250e2580c2310509005e00b8b00a4fb005ca6b5253802e533a923c017294d466600b9478a2cb005ca505145802e52520c0c017030144d600b94b6a233005c88c457d802e15f288fc0172881446e00b9448a1ef005ca1550df802e437a873c01728c142ce00b93189437005c50d5089802e4ae2788c0171e2140d600b9198a01f005c8734f93802e3e4a734c0171cd13ef600b91348b8f005c2e345e1802e17827ddc017206905b600b816c9f23005c8074f85802e3ef279ec0171f75174e00b85d2804f005c0134531802e14c279bc4e5040d284e5098b4a9d83494c7264eab804a005409548c5842a084446288ec930f098475d49779c6a3aec1308eaa92eb084c9f043a980660ea24b9c0331c8d246e3329262920b0764ab346078e6a447a2b4c7391f21017602e856885b7106c303413382660b6a480d2e1038123de2b294de91e714fc9464071827201c2471c1f3130d2306330943c91731d149fa48a38132457a3e6c3e1248d034600b826f113e034225dc56109750dbe279836e86db034c9d342ed8d22194216ec2dd0fc1070610988c1038218543e641c19182084c0e0851f0a56173407993f083832404460889f042a084c47d81c105da23dc85988e683830db40e088fb03f2536448088c1113e085410982ed048a3cdc45188f3053a238a451c17522c90db60e088fb2806227c45b85dd063a0db439d88b886db24040e081f929b222cc35484f12806230418e82ed1172228c1b688a09203085410981c12112240246ec74521b123562df93da918323742fa88c1113e147c2958905048a1734079821327be2352483c47b1d91241646e85f51182085410981c12112147c29585cd11fe16fc07988d504ba392a46ec8c1042a084c0e0908911ba0a4448d48dd852a2302461c51f0a563b6a460c8c3069a2304461835111bd230e10a82130382422446088dd11f92306149821504260704844889f11f6500c46088a5120a02fc2ee831d0636241c461873b03d223fc46dc0af0b7e400a460c351038223ec0fc94d92806227c1b888a111ce238c05f85dd09e205d4354831d06360c3c5a588c11f0a236a46ec35711b9258e3a0896292db1d2c87b4965923a1c3c47648c5a10e2312484c5dd27b50d06277889f06e20854108874522d61f943ee81c90682214247dc89f11d709bc14c48d584263b3a429c5dd0e82446c82141c18382084ca6687cda7e203cca2d41c18f9a070410a821306b6558c4b247cd913e0704109891f0f9a24241a682451d811f3610a82132ac51ede35086a30d4a4dea3dac7dd20321f941b880bf03de220c16c81c88e1f085410883172ac90d0632d937683830a4444f82150a3e14ac10982ed0f6a070414988f7096a23ac2e585bd06aa091479e41c183820a4c3da870f0682239a387c1c10a5e085428f8f9d25ba19421a0c89f042a084c93a871106820ca644588dc83831ed444f837106360c7446a85dd0e6a23ec4508b4b118202fc32e81e912da214c46e86a512e6070438788550f6e1f348218329025d25ce44f85dd017e07a4429914511b9214e44f8371042a084c0c38341067e214c471496d842a084c4b648fb842a084c47d896d896a49f247dc7b5063a147c297865111aa17d410a852b042612d447d863f0b9616f47bb48fb913e085410990b3120d235646a829311cd235610a8213052625cc16784b512091ed617688bb11f6235418d87b5052625d246ad3550a5e085428f86511f3a23a2176c21504220c3c17782ed0e2607341c947b591aa07a49aa8977113e02fc4b687b5121125b639d889f0bba0dc410a8213030e0d0419f896d10a71a840b784f110a51ed646a935512ee227c12290430f6a1f2c097829d11d14d5618e92dd8ea649d288bc1f9222d4a16a2d94cd2159235e1ef83f2913f235c144889e921b02bc486527da4fa23741aa88e8a4fb0d741a88908a41f04f40374f8b8ada090244fc8d71f16227c1458460a28f1ce4a28511d81821612861c5db27ad42e610a821325b942b610985b4a08b07bc9df4965923e0d5447e491b92360d34482489f91ae24e4145889e92ab41141a48955128e25942ed9040a08b4ecc272903d8e22463a4a6c1ef2821227e144852b1f160084208851f28b617349328f8b113e0a1c4a6489f9f1616fc143889f015e392a44fc8ad114e22ec2ed835b20824f6c45981eb2766139444f871120ed3e461a7941c929b22dc4a6891b12ea3e36060910a9f1703542f894289f0b07a439d88529f070a542e64f7d83e64f6a7bdc6af0df13de62c782409cc71cd42de86ca830f))))) (q (q (q (ReplayFast.packedGroup 6 0x107c6f347b58852107467a47b389f213f480f929b0f6637342148cec8f67108c2128d068f3f1364447479d818243fa309d3e51d5d1676309859c8f27136499d477193fa127c575470fa2d2042c7d890cb0255196e240814f01fa128c4168ff3103a37d2194c51d23990b669ab814109210a8e2a1869124d1082633d83a7030f1fc43f688571fba2272012c2091142061c1048025038223a4151836711bd0a8e15187430e8a239c22888e48547227c05f81c1069243a4470429f848a02fc3dc87e504e61c0ca264187804a0a7c226844b030e1afc104889f0546177416c81f125c2238214fc025030e0a7c2288293124607041a4832912321edc1a0c5c103e2413a194c1c10692227c39c90d904921dc214fc29f05470824473429f8d7e082444f832903820d843e9418783820d2444f88ab053e22dc2ee90411166061ca14429f915600940e0834908a222d426c90b10526229a104c2a306820854108820905ee0a4c14f870f0cb6231418388d3210e23e232dc2d505fa196a387c2f70b1a1a6a14fc30905f60c144b2424989b242c2104c2a305260a8c3878793004a070428f852b042600543cf836528b617444ba823904764a142268fd327823b0c1ca802f0f3a227c1238249042a08241088e351c7239240238553053d1e7e44f82a30e1e1e4c01281c1069211443cf8245114a23f446e89028f3f0a8c387879328b61e761098e368e1f1d5c387479385460a4c45782a3068200940e08349113e1e4c228877103e21e743cf86f506ca1abc486837d015e1f7447f93c7127d1e7e0e08369030e07041a4890d015e42c44a284d5127d1e76228877103820d24268933b12191e4e30a82a28ee302bc4a0470f8e221d2448042a385460d040e088fb070e0d9c77982a3042a1c3c1b8876b9d0e0b14769470f8a3e14ac2e582a312e90b6616c89408cb723e417c891c8af3199434c42a3913e09bc0e0851f0a560a641b385cb28b6085410982a3057e38e4270cebd04c23b7a151c3410546138428ac2611e6113861a082151ca20d0415e8e9906e23932151c2131da10a7e1519161053e0a8481742a38f3e1e743b582a30a2912be7ee916105aa1eca1b8c1a103810d06297851f0caa0d04149802503820d2444f870f08a211344548371123223d44a081ef05f202bc1be90b721e50dc6485889f03820d243a290d9015e248a1a0c52f0a3e195c0e0889f04de0d9c14c42d9913e17740e0834912e216eca1288d9123109d61c3829881c316ec9eb402583820d2444f83410bba1ed43b880bf01c20094a1291ad22d61f7480c8261208503860f887410f0d00961a080e10ee2212c85790fb09c212a43da877103e20d043a084ef113e14bc0128213221e140c25684af095609d416c8261120d0b661de889f0bba0dc410a8211237217f488988710cb6120c655812d05b20bd424a88f084eb07c444f80bf0e8213bc2ee8371231a1e4c3be84852032214413a82d90af113863b8834101c2212c85787b503e2227c3a0883b0f7221c482191b310a647e4404910f107e13842814853883a108495a484b9096070241dc89f038220ec425c94f06ce243a41dc1f1017e1e1406f87411096140c8578091083e138441d8ff5080647e4429477181c2070445d877106ce229a3b8c0e1115a1ed444f834103820d248b587dd20324a1c3b882451149038645783410f6a1d0444f85dd03820d2405f81f125c221542de85fd21ea460c43888670f0a206480c80e1005623ac44f892f121d23ae3da81f106821d0444f85bd21ea02fc2ee85fd10e21e140708061015207041a491b925c21afc27f85f50a3e14ac10882130b9610d423182411de20fac0aa91a11d85215644f83410bba07041a485bd28491f4e44f85dd03820d2447488df11c216eca1247b58f6a1f4c1a0885511b3070444f897106c2504242ac7d3068200840e0852b06c210444aa889f128a222c47f47d383820d9c3dac89f068217d447547b38aea366403547718bea070444f826f11b222ea1a0c3410526257a1a0c927115e070444f877111da0d044b8894b06ca240c12293fb250e0fd43d992f10fa645cc4b54341913e02fc0e083490e8a0d0487489348683227c0e083490e8a43648b587e50f0a210401587dd2032206485885df22064374943907f083e02441a084ad125d0d06024839903820d248b587e70e8a07c4277889f017e0dc4104885509063c1440087fb001a201c8fc817306821ed447748ed83820d2444f890f123e0d9447e824527f64a1c1fa87b325e21f4c86889168ee324444a18771122a23b23b8c1c1069245ac85887e50fba136426a88192032251c44f910321ba4a1c83f91f9101a1dc49da494383820d2444f891912961ce486c941d0fca1f743c288192032210486e907f0056084410a88f525b625a49da870f0f3e25bc3bb849d228124460e08349113e0dc4488891912961ce427a85df21b250743f287dd0fbe206480c886522064a1c4a189032172061c350896b04c221448ae84af0f69250e122889e9223227c0e083490e6e24448b590b121b21f943ee84d909aa1e1440c9019108200ac4a3892fa2064374943907f23f2203440287791fb2450424d8f04922b085410892db0e1e245424c891c924f0704010852b0822516c4938367299a24bc97d8293128524be28f93e2924f516c29580210822) (ReplayFast.packedGroup 6 0x22bc0e4808d00da35ac6be828f1aca12041c087fd0ed211bc07e80fe870308cc65a88af1aca194417687d51a7608d46b842a39b2e0bb2119c2390ca10726046865100da35ac83886f103920aec1c082a31ae208cc6b28d53006a14e41d687eb0fea3fcc3bc82ed1ab21f641f1ccb51096350a1c0c3811a890aee036859b1ad5072641d808c81ff0694686408d8ca208e465a80ff1ae202341c0806d1ad635142af862d023635e40e485351aed07266b8884b0f76078427b84fb03a634340b28d4314ea540a046cd7d011a353207fc23b0ca102360368d6b059a34341f188531aa60b34686865101fe1fac7f9808d0b8d03fe29f806d1ad6068c66f80330759023642684fd039202341f480fe8393003c1d880ff85da3562046ccb5109a214c6a9802f059a34341c08d450216329c30f88af0ca207240368d6b09ee13ec27681a30256337c0a5932b0fd61fd43f88ff3103a1de4418872d0d0234ec15d8049094e0b7c4a88b7908de0f0c63b808d00ce197407f8133018207c43c4472d85da1cb2429c2cd1a1a01b46b5922f19be481414b484d915e35923c6c01f04b119460e48d48870307241c082c11a9208ec2af45c7846a34ea2afc06d1ad634341f1c2970b8d0e0614d855f24ce157c1c081c9058a36b403692bd1ad50e062af80fb02360a6c3c68d7119ca41c41198d6507020f8c65a802d008e04760a7811c87c735640368d6b0de21eec1f192ad1aa6145c29180350a720eb466d86508f1b046c14d806d0f1a35aa2afc55f10771c7c686478da8a63392396cd59030b0f940c2471f80da06946b5455f8abe34640368d6b052e068c674455f839208ec6d042bb9aca120434041c983921c7c3c641c985ee1c940f081c905e61cb4118823283930aec686872d04660aec69d823700da35ac17b855f0de2074c0f081670a8641c427d82bd1aca1a046a281c9090249a42c78a548e5b0bdc396855f00da35ac3c686f11a1a0af46a2862d0e2e1c9432992c70d391e366be82cb1a191cb617b872503c2085c17982bb0e3f01b46b58d7d059232a22e3c1a319bd0aee0368d6b1f6206946a282bb1a99157e6a48d0d058e35321d8c4fb09fa0ec222cc15121050ec62ae83de870312041768cf7237d0d463dd83b0823b01ac3c6811c830b13ec27e818485db1204782428f8c3e18846b2928f1a89076e162884c8393053c0a88cbe837b053c83141b79916408463e41758932324209ac65f05f20a740de838080db214c27b8459166e01b4268871f0e2e04d437a883a826b13e427d941500da13dc27c845910a6313c09a8cdf02ea4a8468e8d76826b13dc27c845910a6313c27e901f02e901b627b845910a601b426881d303b613e427e926b026a151c0db82ed174a0d440e485270c56174437781ad254e22820e4c4f712820a3c0e48b7285db1c7c0ed847d23e20d1a147c5470e5a1c7c0f087170e4a0bc417a82170abe08cc2e382ec839313dc5d28351053a363c377829306d106de09a862d036e4a7c036828b09a2074c0ed883b1996206c8b681ae836f04d431684d103a6076c66581ac82eb357c2558d64826b20ec27b845910a601b409a828f05ee13dc392830712ae314a09ac4f708b2214c27c8c4f0e3e1c5c26886f902ea2294532834909f6312c27687250392070c0db813516e60d9c1b28bcf174a0df43549142839313dc22c885309f2313c38f871709a21be40e4817582ea0d945d241c990a613dc22c871f0e2e134437c834900da0d9c5e781c903de0a544e6428f85262f3a0e4c36b09ee13f461c84ed06fa1f9465581c9051e2b52452c45910a62294036428f81820a3c4e648a5829613ec27b8725022a2584601486794d22f4c51f83091625214e429845910cd214e036845909a213e43da88a7166622ac42988ad116622bc45248b38e3e1c5c27c84fd24da103489586f4915f13ec27c9273251e505467248538e3e078438b81d3115e214c37a48af83a6076c89b92a7035522b633a858d064235c46d28cbf0f763352455c4f709fa021c81448a9979a13545ea48a785ee229ca01883a914f0bdc03684590e4a2ccc5e5830705f2311c5b789572196163410b8232914313e46d98daf169e36d2036c06d1077116427b84f90f6f1ed4621406d8f6e116427e883b114201b42d98c4518662ccc5e585db06ae3df2452c4f91aca354c5a78d5e80db134422c87b710761c7c38b86fb06ca13ec39284f909fa311461f8c4118662ccc5e58ba10e82176c354832d00da2b449308b6e9143116441d886789f621568128c3e907713dc62147b789ee1164621845909f21ed4268871f03a6076c7b583671a8206ba3dacc4909aa31023d9c5270a36173222cc7b50f661edc41d83eb08b213dc27e845a90a7427c0b2483b8f6620ec3dac41f1bb61ed43d9d26d0f651ede3db8dc11bce10946a08cf490771ed426881d303b6350469a8cf48f6b116427b84fd1a6e1ed222cc4f709f213f42fa8459081a20ec30c8d710c2a1ed46f380f30f6e14d422e83e107da374c66480491ae21eec2b9885910be3fcc3bb87d51a8648046ee484b808e0124340483b8c2a10746bb44598c2a11623e9c00f247d196e024865a8f7314dc6be47298c3e18846e2928f1b251166394871f0f6616c43da84590f6e379c20b8dcc8f6f108c20e8dc088b300fc28c875f08b24bda3dac7b51a0e)) (q (ReplayFast.packedGroup 6 0x4c440f24f6fa592300a7b5c53f26c63cc27a8c5430db21ca26b8c3470d6a35c27a6c09b08913d0676c9523260e384276fc5412896484c37486dd0e513b2e0088fd29d8b1c8c38a86988d731ad435c9252949329243e04ebd86ea0d446d2c3811b4935066a087889d4b168c50d4e798dde151c736c84b0b95394621184251cb52f6e2d68bda9c6f043c48f4e0b8d764c6a452c547114a195a6fbc753116505fe0bf81e5021e0d1a6fac1e51bcf0b9c1a84d9380da0f7a5edc33704a92e76319906488772afc526843b17b52dae5ce8b6b1b262cb26eec5170d3d376e03683dc9ba71b7c35794091119373e23b869e9b9b22ec4464b7196e20ad2483c6df120d371638883469b832154621476b8ed63bca6dac06d07b136ce0c9888c9b5f1d1c34042d983660b625f9cbdf1796134c5f04beb97d62fca6d6c5a11b4b1ad42984da1a20e19b42984beb949a126c5f54d9994862f7424d8be09b2f0f442b54d359bee01aa5afcb5f1a6a2fc26c9c2cf1855363e7089343266e3b626bec44d211d35e64ed84d513c525fe0f6897e9aef14dc33e83289ae31ae42984d6b82aa05447054d679cb6395c20e8e5896b3044483249078dd60d42181c90706062d626b2c5c12301357e0fa81aa9ab3278424f89dc8cdf229c1ed466b8cde19ac2984d5384de227c1bc824d066a3cf40f24d4d8b560d42347c6890d1e0d42426c1f5109935262d28530994f13f40cb818b194d35162af86589a830cd40f2423384662f0269dc6dd0dd20d4269bcb5705fa2f1269ac303148d13b602d84ec9a3b027406b4cf799ee1a0c33f8f749a3307d40d44aaf955e0bfc5024d0d887a4072683d289024533ee2e886ab0a6133de7a8867b1e9933d637c871b19db15ac7c84ce990961ee42e84ce581323d9c1294cdf8e8e1bda66dc1d7039e06b266bc71b0e221a5a664c19d0322079265fc671109532d60a793d11cda1fd400587791a8532ae0a787e9204e0002654c03f25ed329e0a481e4991307d47f148f9a65619ec47c87ec979b1b8438b4b8d889211825bbc5490b99061e33d818726552dd60bd869e968714e466b4b17808e154c9164b0385963c0a53acab513ee0c2c5654a698e3e02da4bac58d0e9e415ca5d897188ee08aa4b7d2630d36151c88d40f18216009a072c0f101ca07924b5c54b2a3d25a672585351c9125960fb817b0355255e79e87f692ab54ac5a549518302132a4a7c1d903a206aa4a5c0a7004d251e087814881c72e348f180e2928b2f6417f8b76928724b4179855b0b2124fe2e98490926b51c4250492f90621282493c66526b1248e0f08b4a923f157c15a491da28a133248cc3750af60d4248bcf870c0249ba48ace411d8a3c52488cecb1c8e0984794490f8d32198415a48f99fba15da276c48d226105760ab815d11f20624276490d8146104a485c54123c9241e17f830b16e9240e1bb813b03c9240606780c508c523fe0fb84fa91fb4eac74448fb85f63d0247cc0250e3e403a47ac74b09c61422478c35100da4b2a477c201027a059a476c0d1050923ae13b85ae91d310f4847405980b201540f248e78a6e3f0a472c53f2139238600f812a91bf06240f248dd882e556246cc0a103c9234e0fc817b06c206a2462c32102d122ee208840f0b56132a45bd11903c922d62a38d6729de189c314859d0b9522ce332869c915f22bc0aa814f1d0d22be70981511c1122b632788ab0c4e18a42e348aba826193a036c06d21d5229e036928c8b3b01b42ce48a580da39e2450c06d1edd221e0368ea490a701b49a6484d80da549a425c06d2a4120ee036952e8fb301b4a8047bb80da4c823dcc06d2a59005e03680168f4b01b499a478980da4dfa3b1c06d29c91cbe03694468e5b01b495f472980da50d2392c06d21ed1c7e03693848c6701b4319471780da515234fc06d1f351a06036945e8ca301b43d2460980da4b522e3c06d0c11166e036869e8abf01b488044fd80da45c227dc06d22f113e60368f92822301b408844f780da3ef2276c06d206d129e036888688ef01b483743e980da40c21f1c06d1f750ec60368762870301b47f2406580da01921a8c06d0e5d079603681e4852f07d49668166851f13a483d41c98de6173a0c2c06d21d60f6a046c7512911020e0188e8680db0a3c041806d030a13ec27c80ef247611da036c35100da12046b2408386a201b424080831a1a0a5c67d408381060d440368481070235c40468d7d0cf607221c0d0711ac90d466ac87d9030901b603684f709f631da036c4f709f601b48c5806d09ee13ec9f78087030901b60c2871709f61c94036869d07e2304a036c08d09f601b418e8b1680db0bdc036888e8107020c0c284f709fa0fb458141e1965a1264594408383c2373c394818500c20234036871709ee13ec39284fd051e35c434a85370cf6462c3228c8918ca4fbc43c80831fba3ecc1a880c120950aee2ab8798851f023459383f10309078615d8d5283930a3c7ed4185996a07240c2808d1696023427b84fb03a72d1c24c8b42830b163c0f081d30abe046c0a78165030908ce5de849b147907260468b26830b023450840ff8a461952046c1c9046603fc0468381008a35f46ac8cb51a1a00b40a781851ae21eec3dc867b20c10e0604680ff046607246be8d591a1a40cc1d8854f1ae21ee433d950307c5023638f808c81ff) (ReplayFast.packedGroup 6 0x2d2c58d830b142d3d4e1838a8e97f329341848bf89bf73d747a984231bf53d767ab8f61082e3d725a1c02f2a19143e1d7850f16854c76778931d1dc551065108232a87b2a145488499152d50e605792e4a0bf498c51dc66524dd28c651d8a4d06aa28c27aad05f0ae53d4e7aa841d1ea539567ab8f5508523952986c0a714364c32a1ac6ed0b9d50cea058168a85350a4823542f88aa50ae93285cea62f1d5498b5429840e18540e45427834e081a179d45905e5504e08782b4a823399433583f2a06740cc1f9475783fe1d5c1c953fb89da11229f8c1a103824dda9f3c21326c54f960e881df02d54f8e1c68bdb06a1416e0e7905aa7bf15746ed53c78a2e428a791d0a302d13b267648e4504c23c8a9dec24f0509074e0e98b4aa75717c480080d5284d4e8e304853085e741a41eb92cf0aca0bca9c8c5f101aa0a126becd7d07e528ee1ad834d14753b46249918a8cd70d44453867285df19ac17745159c9a14547684067805e019a98ec25f1d7d29ae0798ca894cf299c2de8a6a9c9f16a42d683b09bcf379c7278e5aa02340447784bd1a63a2f427dcc38d07162f6c53193751f720d441758d40a70f097475f538581e64bda497c7f10cf624ba808d4c91dc51926651849d192d190e324850d0c853fc67f8901121f54dfe3f1886d26b14dee1e58460a6f3151c3d98654a6db09ec9c1439d873a17ea9b3cff90fbe21943e253638d1a1a1c1f18717258d4d5e1ae935725554d662de85faa6af1c1c731534d82260d1299bc10f056d4cd61ac8c8a8d7b1af41ee4b2b96562c8c5888a9b165e257459249d993b2261424e89e0a6431db486d86b3057133b693b8ceca6372f745f2849d1485394e9ef8e52866f0cdc1b4433185c20cc40f248fd93b2277424d898485870b0c47e46bd8d7a229a983c28525c317c49d152d7989a0a128bcc1d522f14b560cf819303c906060c084cea5931a6c33294b12a3a25aa95fc7270e321a5295ec19b031e0792681c2b726de1cb2087c10f1a054ade8c185ce9b2f365c7c852b58bc615aa956c0650255485e3a8874b0ca53c5e3a894d49caf199c34a49a39e2e3b42458cfad1162485c20b8e568b97151c42586d50b9525ee4d2897b0936268a950cd4d08194a6e293840ca51f4b5c29394f4a51b4e7431690378226043c81b82b2a513353420946978e8e1a5a942c65724e74dbc38b4d4d8b4e3532937d2b714a549b6a7794a2a4d30c2c9b652678db24682930c6d723412b4e569849b15a948fe1f18d3b038140c68188c02a45f19341f1522d8b5a16a434752278b9e1d1c8c18694a42f3eb472a50f18e0e43c2909c43d242e4bba900c7470df1478e0e78448a37f4b0c8c551b9a70e104420786b70d1d46ce27381b0a09700cc82551a18e361c4434a518d892a123c0a094f6a3132b446228bcb16de444c53051838a8e1b848c0c84b0b993b5e29394e285833b5c74582c11de93c1e78391811e12107c71f5181882e106c7234f079c863c1c2128f18a2f307340d4488189ae2202889c1eb222544d60e091348e4b07d4392480b8aca202a71bc1df1c6d447e0e0937a960317c458050cf8afa447a09fc13f219d45ce1f693e691ef016c47b5171896e1464209801f0a3611ea8aec07f00f20214012802688ef085c23b514387325582898c7350bf106e60bd81b8a2271774a7847c586b61f1273dc3611cf51b260f886c8a213139ca17510783ea50ca703c295004a381a880c1c1201e346286fd36721bd43b61848be49eb70c1c1828a7c9a6f0c1452e4b5f9a6e0be49c84adb95b62d7a510d1b705f20c145104dfb88323d6a681c11303c933f667e8423084a340a67ecdfb084e33f2695c49918852e660e090348307007c0c18d2a859f2c8c6038b9918120b3c5b34f938e7243b21a7cc8b175e0d3c5f04b6b96d630b2716c5d30925381e2f08f92947f07b451f4e059c5a381420c8e069c5b109c20d8e2ca1ff04443ec40238e6e008c28150f789b22f9a818d031149d43d6332951c9b4336841a850eb8e921bea868c0a3081d42e605980b5004d42de199872c91ff23fc1b450af8e2e449a84ec6b12041420e38e86faa0e31cfc1bf506fa33a11e47054477811611da1c0c5210a4e19cc1c04db3a03a36ca832d5250d2d413e2a3904ea0c30ad496f43fb80ca0fea827c7170c9d412e01a8e309b2f19b46cb5043a232029a48cd11b123140de1ba81e4a067016c09e83de8f37154c3cd916090df21bc6234ecf8a420f7a136c35b04d9383e707825f1c29394e9f88e4b04ba3b3a727ce4f04be394a818c49b17fd3e8679e802700ca059a7a7c5ad04a93cee2d683509cbb51cc1294df59bea397279cce4904c23b326fac4211f41379e6f3826304ba3cea6f3cf4f04c23ce219acde706ee2f6c19a8df4a05f4b6ca2c91529bcf0ddc12a87890b5a379a814c25504a614647655027980642c45dc5025827a19ca5eacbdb204a0dd44539025066a06125d3c55b0ce52e465d38b9106aa2f52812c25504a614849bc50218e921bda5b6cb6d14ba28841808a3c9fcb1b742d085d09f8719940a4432d98022b046018bb9065a2e627dec2ad06d12db691382ff06162db20dac5c1036927e68c48a509193310c4478bca860727e418193bd147d0c0e18188c89f77127c5a34f9b89120d427c9c5b10a613df62a085cc9407280c5778af29eeb))) (q (q (ReplayFast.packedGroup 6 0x4d29fac09b27e91b2e1ac86caa48f151c92350b78e3a42daabec5d70bb21e62a6bd4d7168d1e369b6878caaf719a48394a03a3164fa49898a030bb63192abbc8570c8531965368c61093e3192abacb030cb23e726d6cdad22ed2d6e1858b5a955f2abc55e4cf58e9a33d2a95caeb176632444458c8ca7a74f4c70a54dda23206baa6cc22305094c0698081dd22e9525611693910531505e9b68350a69b0ad49a682b29b2753746c95387a70e3b8a82ad0010531082629b8208891b12340f242b9a476206c15c478d8f1a0d427bdc299045a52526c9d05107e646946c94e7d87e6118422183cb0cd5044e15a82b3022639f21b6c21f05310a9e3a584e31ef50a3e3d985cf06da0a9c0d1803d0fb64a049789417051e44dc839905529b2074aa6ad4d5168d536601e80b7012a0654054957502b2096c46f541786da0a9c486c03d247604aa153c36d24761ecc2e782a7051e021ca56890d03a54b5e18a9416921b0b0c581831505690a9e2e79265054e0b0c7dd42a786da48ec3d985cf056a0adc40d916d20b24bdc15382790a92150403f824105c213ec0fd83f326f6462a1b6c36d121a049c09481f50f66173c012940505320344a38847d29b23ebc4a981af0e4a05e411092d6a9b30db44868129024e03441bc85cf051e1ecc0c694e319120564aba81d2a8e34b1432c813b0f7524365ef836d22f21eec68c8179189a07d42e7828f280a5004a4a829886db173cabb81f928060c3c14394d9047608e493285cf03f20db47cf8953035e243423084490796462a1b6c5cf0f660db43a68373254e1b6ca9583f328e24dec33955778b9e4994abb832308c24fa48c5557785320db43d985cf2aee3ebc3ed93010cb255e67ce8fbaaaef0db42e784e711c2534c8c5846107964002a39c21f20d10db62e781b109d246cc5ef95792aee0c8c0fc81a9045a08e4486836d0a924d845c6436da2f2010ca39836d08c155e6abb830f05ee0ddc2e781b109d2134414c822d2af209ec3dc82e3058652daabcc1b109d25252abbc5cf036213a45818fbb9f762d2aabac1f5004a3e7458192c502161964094817b12064e9c23049f193e22d2a581d575058f0b1c5818e88858f0b241638e98aaeb3b8c77982cd1d0d55ce03e957180ee009aa2ac71328a955be1f28448a127047c8498642aadb4244115556784560902ab0c3f308960f7a819d03302d53c8e1f68f22aab30fac12049f193ea0c2c4f85551821e0ac2558cab1091d2d461e8848e963308b402f4afd941e2be45898a9d22262ce2551c7070249029e0bc80a6942b2d4458c8afd142a444c5514b8d971a1192aa4d311035554fe33d853724a108061008164aa3f0f848a953cf804a0f84a8f8460a6533e6c7cf805e9af335e44ee4b8d87c22e327b6c013265136d69e78f0f0a6e3c2a578c37505612bbe39781a894074c4ca9f93b88eb73db46da438987121d6a4ffca0315de27fc5024aef94062bbc5785541813a015c06b47298daa1b84394553f91c64f5aa9cc707214d51ce0fc91349f370704a3991069b2f365c6d049ff8932127c4ff46338c663e6aa99c2d5064554be2828e6ca99f00bc01a8e089a57533c60e4c3f988e34ac61f552da0d649c4291891c975b2eb48b04c5f862e08aa5efc1d7039e06a24edcc5f13b62f7c4a68c80aa574f741f9433d85c20b8c19e890503c9549e77f95218cf63c0aa8fc449274f033c9d353dd90964f741a849538e2a254a3b1c10f0ec51f6e38987daa4d7117c9ca845a86bf0d7c9354f5da5523d72a80c5dd024953d6a2a8492a9e3538c0b254e582b20792a71c199031a0792470c01111c13e6e83984b91f36536a5c9cbdf156e2e4c40a8bd692970f3c222843d12953eee7dd8a109b6f19ec6db54dfa2aa196431a917695ff2c6c57f8aa5142e444c5a9433d83ca0cf499b4d978e3a365aa6dc63320d51e863d092d0a9af2d3426a8b44a9ab2d142698b32a83f507c5f3834b176921ce43993bea99f135460a54cd83ea517aa64cbe10696206c5d754bf827a124ca3cc71328f14cd699a8be0a96f2c544478b46a94f1d9c8c554a182fa1322a4ad39108c10bd67d7945f05e951c6a3883f2a8f31c6c3918da0a8e706bc0bc900ea8e30f3423054618cb20ad409b8164a8b7516c4dc545f836239dc962545b8fe63e1a439c8730bf5516674a82cd1e5d515638d87230e4e3682486c5a3121940de81b82b498fb229c298417598fa05d464545ab8b56402a4faca99157a0c244fa5453832a29a2429c19d0322214a83cc18b20f11e362d6833b0f1a1d8a267d145099d51260d2908485fb0bf4a24830705f22e027c6cbbb17fa26f460e8f8d18150bf6a248b5d05fa2f92596cb2d18560c1c5e04f55808e154c7aa54519a72133aa24cb4b162a0c0457d53a5817e442a9c9cf910ded061603681e5030a033c01351b780da079404e802696bf2d7c8db48d9813a23628dbcb4b15ee0c045884f6194fa290c1838a1096af07bc8774a21a36e288451e82fb16ad3d7622081e49e9b52742754e0f9c1e388a72dcd4d200d0f560a283d49a6f396c9c98d3716953cee04a8f4c87ab034c1ea47c38f863cec94a4f53938a0c2c4c04e5ba74a2f1272cc61904812fc67ae8bf11ea6291a5f8c309060a2fc272ace551cb210942138f609cb3396c2118e58a81345dc3f99408a88f39f43f990d09ebb) (ReplayFast.packedGroup 6 0x223426683dd87ba409a1e2c5b5122a000402487731fe60f0c1e284811d6d0f763da8c02867307f403380cb0476020483c80eb1fc64f7c063812900e2079448181a5240a0a2414a8339231e465c22985910e22532ca5e8edf12a210344468bfc867308ec040823105124fbcaad8ec5034a481409480eb052a036422d862f08923daca1f85af249616d47618f332441032e063806702520a4411d8081052a163c44c8fab0c5e032c17e90108197019c11d8291018e48142c7845703fa020480a8fab034a0a5409488990c5e0a2406485af111a30fa064c2fd27c1031e033823b010205a2033c08100cd0316093890680cf03cc29289052816241429281fd00ce031407580c700e205ac80a83dd09da564c07f40c783fa05643dd81e5031607f414483210f120ce472940c580ce24140938129018a3c943c78fab03fa0a24120869f0a2e148c07f85672b35031614a81d7018a031c06480cb20b640d4880851f0a5e2a347b8865524ce1a3a033d3710512248c9088241124624140948127052203ac0fe815917321eec0f281fd03163e6c022814b01b2343403349238a4a24140758f2512461a6c0fe878f05220a249b8829504821a7c8e9911ea34b39545fe511f97fa0bf472a4923834a0a549b8869b03fa0a240389341202a0a44491926509ca114c894911f28122cc434d8cf71bea301a88fd16f2067492c5954923834a1a6c7a6916f12453d3623e8f4c9e4b049c09481fd02b208b45cc81e503164ca25ccc1a51732538a482c8c503fa059488f829502d20e1c1a482f70a4a241422994309bbb1c5438e86f68a4b14940fe844f1bba3c9434d909f20660fcc28b85230aca566a792c3210a493776462852496b30cbcaa84907a7e2237c0d08b988a4b07f42929015089e0a2448381290482423c7d583f30f1e3772483d4b50a4b0c6c0fe844f0a4a056407980eb045a538c3dd81e50316407448383e12651241e0fe8f9b008a052c06c80679e0e3ed40334525889e115c18a81fd02960a5406c91a502ca433409b911f0a4a0f840798289220e41341c4933d16b23c940e9452583fa059488f8139234a113c22b831b052a0fcc6c98e6511ee14949bb91070712241c45383690d7613aaa89c23b02d1504e87095130f1118be46194128b2341ac317919b0b2137760fe8ddd1fa1566e34d951d0cad566696386d70761564ea8e90a4ab1f1d2c9ca5569914e0f72a18cc19177650c4ab452239776223c60b51918a464c448c84e05a9fa449a482d1a527dd13a60239222898b381427443898dd60e22051c0a3098a2412ac4c09108050c065b78c4706022f2aab4d40f181540ae9cf8f309ed73dac81555678a960edaa87c2631c2913162628412a8632ff49bcc5bf18312d665ac936f173949665628b9b1832222c60e40ff8a2e03fa19cc29526f10286050833924b24cda99ec10f267944e638c913880cf3bd40338e14a33f1a7c1204067805e467c033522380ce00bc91154138a8238ca9cbd5690ec14d365a58af916260c0480853418b22196299ed41326de247a6f6c2cb1bd94be6a878efe897f12fc86852579bea409a767c25304aa00647675163a17e0a149c893969beb37d497c45c38b8630ea87bcec31c564cf42da45cb8e361c442e54ddd9bba09022c8c5230a361644ab34f259f2e38449a18ed919724d042408f24a16b14dc92b50239e723cb429d8f2e9e7314dc29a8f309d4b2c744478b529d4715242e6936123a650c42d1800f22c539f61318e489c67173482c8ea49c573ce47964e29a82643849a6497f91c625fa63ec8e318fa07a44db4e0384aa394a63ec8e312fe291a501c42308323a8a274ce2b1c52108470142d9a2a60b62263c19d14d10f3e11c8615004a08ec8e283cf0a8e22d437086d5098e1a243258c7d07e5131e1e7861526f10f3e2748d2514061d1c8c784e90c2a280c18e82991a4a1d1c19083170d7e08ec6da91c5045a0bdc1f993452342449446088a72402199481182852406131c23083cf11fa0d94653903f0566548c7089343196a061c6e08e33084a3caa47ed4d5296d13a6692861514060c7414c8321238a08b427484d10b660bdcac98461119219949c888fd048602bca5b8d9926720d5c3a190b506fd280e6928615238a08ec5208a03062a41ec14787b30dd21b7473e4a038c2a3494520828f0dd2463c30a958f064616cc17b8a0283cf079c0d54f9397c243dc5e548a991521364ac4497f83e225fa578c35b1f25247e578891eab2f322c26b8c7ea8a700f4a294c7d909631f2acac4550b9d564e3dc95918be21182ac7c387051d55b604a80d694831bcc1474a25944a29025d1cba32ad931ae27784f309ea31aa9fec07727f911de23b822a96cb0bec5b2558d8d0644f2ac5cbed09ae2f3aac4c8a909a62fba408c8111121561e589933b166d56165a38b3309b22d32ac1c2811a3956063a8869c92df183c4b74b5b8b1e1a6a48cc4d309b232122c1c583123125165ad8944a2df45bc5815409861a5022a23c30d288d484e1f39212a16f1c4485b4b518cda2d4287ec36121f9513e3a888b2a77b1ce4a2740cd819a4ef2580c0d5160155fe268888c81e308540784d4984263522499c025052a24ca4afc025052a257a821c01920852dd61ba8b7492331d3c48c4db3831e36ca7a8c6e51ea1374e36e8dd2915b150c45641358696)) (q (ReplayFast.packedGroup 6 0x7940a3918a87b30dfc079806703ee0a2447083d9052203ac1918e53014210ee12b82530b5a4bf21ecc45708a6019c0fb8289052208b40758323120e4b6c9cd43d58b5a095a172c35105ca25c21d5c80b07e64b9a1c4cfaf1cee1e221bfc23b0039001e77a8ed5000e3c0a19ac5170a362dc2153ce21029e3a520f3c561088d061e02d814880d3531498f40458b7e2fda00ec01d00d2011407580f301ee0a543d98335266d0116034804500ce0b0c0c380690586011400e85b305ee0a4414480f302fe13440d8417f852a05fa0c3c317045a248a0bfc9051d49031e0f681f3141501a607b80eb045a03cc144801d052a011403385cf11861ba40348317018e113c46b92db2315031e14a85cf0dd2019c22d80c70086477488c83d51849054e96d8c24818f2ddc65f8ea280d3007414a85cf118608b414880f30512011417b8067064601a422793d91a76199422782950b9e0d242d9806706ca4ce46cc874306fe503c09287e10bba1f2c5558a9e80d30a5403385cf08b6431c02191dd22320f549374045803a16cc14a820508ae114c02285cf0f661d2c153828927b20a4407580c7067a01a2063c2950b9e0a9c3d982050b6640dc034c2c31655011600e82950b9e07243749394803b03ac14480f301ee13ec03483bd01ee03cc14480eb05220bdc06c801d02a6113c1f08db5018e0c5c8d081e70d7e1d1c892943f02fe23dca888e2b0b6a3b0c0f28045030e12fc3b0925a83cf36d41a4836912ca13441d581e716b20e24711939f2a4632d47544389852a1c3c27441e78b6a3b0c65a8e96818f01a40a983e1089e007407b80f3051203ac116829100ce0a5406c83d90646031c1c486df02fe235c45392db07be011487b40c78692019c063886f1b66079a063c067052a4ee443780c726250f66227834905ee0f621d5c067052a3d941d585c1117242c421d43d980ce0a549dc886f26265314a078c6482ff0f84227829517b63504453805b11ee078c1a8848b0b522ac20a9c01d00d203dc079828901d60a4417b806707b20c5c8d092af087a054c51d912482a70d24033829506d223fc0bd896509da23c4268873102a62d640bf823309161db45e19027178e2ad42fb8bbe82ff019c14a888f06fe3d9457f87df273e21943688c2c82a70da41a48067052a16d40bf92df204e06cc990875b178e2f0451e8bbf02a64e845e1475b911e48f46168881184d1c3e9b9890487b3007415543d7a10a449200ec06901ee03cc14480d908ae114c00e870f0ea202345ea83d907ae4b3c3ad8e2b001e145c79c8fd311311c3e229845700d203dc14480eb045a0a44033870f064522662da80431b663b0c88c804524b51c3e48392db07ae4b3c8c8875a80d303dc079828901d601a427dce5322f21e2419ad17909f5028617080a103c90aae03392e680d303cc7cb80f7051203ac116829100ce1c3c16a8317066a0aac03482e103ca4c449a4918a80d3019c06c8ed91c224d0c9d68899009201a479c87731b1e3f1c8b092190cf616fc79a42ab9f2e251c1708d410555251e0338923a5b6284a19ac2d501e63e5c07b80eb01b2114c48389231db238449a1804900d23ce43b98fc722c23b044c389a31e82114c22b80f701e603ac14a8335205214144b2492388a6115c1a48067052a2c445918a0d165e2c940f588d4866b0cd49c1938b1d95241e14a82e111ae1d2c47f48d785c2043c68182af1ee91c3e1a480f31f2e03dc14480eb05220bdc033829501b20c8c33a88d70e1e2d646a0889903aa06ac26884e9120a16fcac3490580ce0a5457f888f14162a640f6954c8e1f2454715870f0b69235e03383230cea3e5c14a80d908ae114c3a8933d11322c445918a9b141a2cbc57b85bf2225226676c8e1126861c3e2a8804900d23ce4a81462f98724a1c56a42ab81b2245471585b512ee012c03485150cf60aaa2c8d4c318b616f462b456780ce0a546b28067052a299a297c2d9128d1496332912489d32c7499d8b5287573d9499d8bd083fb1bd48428cec83c7113c46b40c791aa3192040d3030ae9019e0338081018b0dd41b98fb51a95020603380c5034202049f280c71a4e08ec0d2814b01b2427c6a7921d19fa0eac65840c780ce077c06281e306e623fc0d287210e321bd404093e50476022c0a580d9254e353c90e84e91961031603381df03fa02040b2406783fa019c05a80c5018d0ce680781668373062ca7240cba6e62d22038cb372b0a42c45894067818e049c0948067047608c40408289052a03ac0658339038214942a1870f037238142bf936300e21e3c9659375201a4c32292c3390196019c0758291047608c40fe8289052a1494865852f0ace499427284530ea24cf47ce90328a5f019c19c81c1018e04a411d852e8acf019c292858726b60ce40e080cb018e03ac094823b03fa0a54a71818d1e7a4f7c762955b1c660a5466f845b081213aa292c3390196031c033920501d604a4148823b04620a54a7e9471210e3e745a5856729c6149409e84e508a614145d3862f269a4a849cb4567838204a4297c1fd00e25372292cf9d1696538c1e2c13d03c10ce606580c700ce0a540d283391c0a550c065829508b610cc19c8067018e381434686871cf215fc09380eb03fa08ec04090791fc634e49ef81a50692481414882310512052c06c83c5042616bc5ed8e4f24fa) (q (ReplayFast.packedGroup 6 0x19c01284f7216515ee093817b00ce00940d2949b121e15ec66b8ced03460694094812702f60dd40fa8067004a03441268aef216533b6033829899af05eca6f833e921f04a4093817b06ea07d4033802521963eac481805901a24e9c68e823720ae45da2bdc74f0af60d0c7d8890e8af715ec82b4cbf84ee0902653d28d068d316e13d93ea98af07540ec8d40891b12341a84393a9ea077c6d0420384060e4a2afc6651f961a5219ec55f06792fde2d18b7697ab2c0c5a541c58bba16f40e24bd18a6239a40664bcd8e461c6c389800f002622625dfc71305c6247a262c4c502aa3e9a429c7d310a52e9ea3c848e9733168467d4b71839e07740b34b4f938a26fc24c89c2966f007c008824d11d92cbe2a3940726d21a3c6f14b2b85320e1c1204b2587c24392589d03f08fa173a588c03725ed2bfe0248d4295fb199c34b4af9a9e6411257bd4a5231527d621e83f293e327c44fa8307060a2812558cf6115623d6c8764ab196960c2c58a4aab8c5a51c494548e383821d1c2bf8587272504660938118870b238c1c24a9f8c96494a54dc7132aa91a1639f868494cf299c91d82b6951b1ac49934a67aa9206c2532d163200128fe91d814894073a845018e9f083a3a7250bc45705312856110829894170a644c3c27d0481254e73482988fdf1fbc1d748fda7fe0c8a3edc34d16111f06079890c8ec3096412985210b520de41f1472b99ae1bd237cc7230e56254c8c185f68dbb0a6418e940287f7176c3b041e389ce1abc3a683670df105fe0ee93fa82870c6c14c40e9892a1244389871b099a1f62050c03902cd01cea8486830cfe3cba021c377257e0c8a003c615000e173a00ec69b25cd001e47e80070dba07dc03385490a8e150428f926500e6453c07a804327f2007434d824121224b9a039d26511fa001c4c386dd03ee019c2a385410a3616cc03981d503b205f407a818b0fb64494050828928be3e741788a0902fd01ce47e8007130e1b740fb80670a8e15040d786e91416050c0398e57014203a41fd407380ce0c8c8928665011a01cc07487a482871b740338987000e23f40fb81af14160d9428d92c524ca15242a385410d3607dc0338517142a1f0407580f503ca050c0f18c24942b07dc28b80f50512467a505c5470a820ddc95f91ce91fb03cc36e40078dba03cc36e80eb0c2a173c27386dd00ce001c8ee88e129a615042a392650a3641cc47e81c9130e07dc2a481e5142a44945054a158a82151c93284e70a3641cc47e806511c2534c68886db0dce1524391889914174ee47dd886f06ae4f5247ec72703be4afc76840078c2a173c27392650d7e07244c386dd03ee019c2a485470a3614cc0eb81d9031a05ec7da9337058623f45088b1505fe001a4c3c2910dbb18542a486dd079e0bd24b8d4d7296d22e69118d2b182d1b7630a86dd2806173a36ec5470a821a6c30a85490a363494932846508c20a3c36e86e9117209041f991c5053208841e5821f282122e669285470a821a6c30a926508ca0a3c1b28461117208bc9d5829892cb12448c5494782ae1c9219ec33d206d248e376904e910308ec44049078e92150c36a85c50c062f349d14905836646748ad48f19e8e3d247a58b4f1e89235e37e915f287d230e12085430afe4f9a45cc3e708c9084610b808b042248ba455c60d1ef922663408fc28eab14243aa845e910f1d7c1dc9106910308c472c480b8c4203ec68347a185e6454a070c5db01c11d8606081e906164f143add3d70fca1e1440c930b01bd1c3e2d195308dbf457ca0b46d18da22f3c0f58a648da307cc51f4693979e29941828b368d170bfc1828af88c6f150c45545f78e2a420a2b0c11129ed13f6272918e89f70d44171888689db436c1868e0a89d301d43c7445b84263cf412c825701a21eea223c61523890f6602680d686ff499423242f5a85611920c3d3d31c0101165e885c1008902361bf80a1011a0a540c382f5062e03ac14a85cf0e8e07dc03383d9031a3444a4487a487b30a542e791a124010bd614a80a1011a061c2e786e929120dfc0508067062e0f620bfc067052a05fc57e8aff09a628520c3c5870d161a4c8c0408d8476028417a808d2342337a046c37f01420a4418b80f303ee0a2417a8447011a019c22d84d1234203aca71806509d20fcc0c3848b1ca616bc3c844e99662495c2d78e5288b703cc0fb828905ea116a046c08d00ce34440fb9197031a03ac3d2444785ea03cc050837f00ce4ae48d08cdf088e13a4a0590a30f2223842278519082113a60fb828908b70e24729444788ae502a17ac0a106fe06941eb80a106fe06948d0829106d20bd40c580f305120c5c03380eb09fa111c44685af20c20d1c29386370f422384209444780ce0a5498f918887b334440758ca685eb0dfc0d2828901420a440338041234250fc7e8928b0256146496f90e109f9031e0638a1703d62c6a173c81d08d9028611d8291088e0dfc050829523a61ecc2e780f300ce0c8c17381f7045a03ac17a94e3254e050c0a382e107b2309217ac7db05e90b9e0338323088e0dfc05082950b9e1ba436e80eb051203dc0c581e505ce34ec9ee93d9089e4e62223c0a1052a50aa1ecc06706464b6c0f140a187b203cc1bf806703ee0a244708447052203ac1918e530142094c7a68388888f0f641bf806703ee062c14880eb0646) (ReplayFast.packedGroup 6 0x36403380810cea0c8c12040c59a9e0b5c90e80c51ada293c030808b042e0de45954a4f811600bc2fa8a4f2a19111e07a8446996308e465846a785ae48d2040c047005e14e42a9808085af08ec6a7808b06ee0dcc6a3823d19621a9c9f28db30ee62db47f98fc707ca35549da82ed05ae4892353c23b1a8e0ddc1b9858f0d4e2882702c5a32a091a9e03386a69b1336248e5469d8c121a726ddc67d24a1097e74b825f1d051b1672980f307da3f3c1f08e0f03821f4c01f9119016e53a46dd8e050dfe097c7fb8e830cf60b34362814f212538167078e971e623cb478a802d279536ee0e08e5301e61f4c01f911929d20fb47e783e11c1e408c7448eff1dee00b40a7952120c536de7eb8f0c823b00b408e48e7808e350c33d905d11cd35162938412913710f4805489783f206a243ec1770986539c7d447b58b463b6a15dc39705751e2e2df94368d8324643da4679a6ea3432323c9a30a2a3b04130939e8c8b3804a878e2282ff16bc3c48f4f26ea05fc1a8429f815e557c14f461786ee19c425345558a623e4442586fa88f318b4a7c43f9a2e23f440088013251d0dbe085812b258a0694a0493a728e10a9e65f825681fb3c6c20e8f271e36106478580fd22fa388207ecf1b084239240d18f1b1d2a108472480fd164a3c4a107d51b0ece0ad207ec4211c9247bc6a28f2f0a3614cc07e8f21041e188423c8edc841f01841538f2f1b6e0bdc02483bd005a16541cc86450cf211e48a68edd041e03ec44d88970f16185c7f987990eba21f42ab855507f2191c1e186c106dd11e6872811708f2547c15a4645909a453476e864501f648526dbc1690d3601cc53e40fd805a03f403082a709024b043b991409a8b10847cc8e4898b7182c2324bd1a4723512010c02117a1315e0eb8c568b5316a462d4db3805e481a532c0d514c916362c6945282bb16340ae44f98b1a13e263ec3d521a5267e3a5899e977f1c8c5df4b1787ce2c5a08cc137023105fe391817e8813033c204497f98fa13fc4bf4d8f80aa560a2f5c721216d03362f580cc9acb0a543394d4b832a237e2c688de95df2bbc0d74d2b8022410a287c5350a1d349ea6493349a3b084c8db4d0d86e64f8a683c1c129b9340e2a193e699fb49f4a1f499f8d5e267a676c8d904ad335e0e081f529b9285e190869a8ce7001c82c43038b1e183c339837306ee471403383031a8d19ce307858f0a824d8482c8673142e0a2458091752602073c3898cd6942f19cc307858f047a285c67682991fda21ba676c58f19f519ce2c7860f0ce61d34374874b0dc20a3c1448cfc8ce7183c8e9858f1efa16842a093610f660d443398ced0c1e285c2c7823d19fa405c4374cfd853233ee033886e942f50a450b4ced8462183c2c7854126c241641448b01050a073c66bc4610a122906a1a8a40994f019c23241c58e6a0712615ce491d9a097477f459f8b3e17ca249c493092215941ed41b983ea06e239ecc2b0e7a1cfc5e04c2b98561d145e24c7395a23114624888b174131be19093a8822347f425b852729fe11ec0ce8110962f10f49774b118d0605548314b0f8136009401b89471e7a3322583c0372501293e0578b16934b10f468f49498a9247b224bd17b0eda112438d8496928f4ea4026804f1991243e5918305149d241e0eb81cf0355220685f93912846458a257c7eb0fea1fb47e38779095d1c6688685f707c51636918808b042e163411d823d1cb1163690487190e4e163434a872106ea0dcc0d086f704a322045a582511b6e36ea440c37506e6507c6a546a7847a22048e2458d921e1a9c079823d238a4f942c68906921f08ec353c6a7121e06844a380670642068c3299139226e0f3a4a3d231052a2432487c6a70116085c12080872376241e1bb83731412351a353c0a92ace096a0b8c6a7054a05c2461cb53052a2692091c035024641241d747298a8e241c394484d85b211e20adc1f500ce009403e807702b64b549fc458383ea019c0128d191f1e55cc828457ba83e09461288b0e868f07d40338025035a06c4828809702ee00dcab8425186aa0d6c583418383ea060c2bd91d9030623142bd818303ba21340fa912f02f6019c0ad82372ab63b141288347050a252471b425180f6060c426815b2ab6230c1b08ec50af607740fa8067004a3cf46a982510b060a62461c15b00ce0e845889176909b15ec0c186910c6308f40b4457b83060c840b4807b03ea060c190816702d244bc34d905703ba135c2bd83a106ca5454318926311a6019c0128f3d014a0e7c0bf86b980ce3e32318c183064205a403d818303ea0c840b38169225e1a6c82b81dd09ae15ec1d088d300ce354c14c457b80ce2c4226bc17b194d13560f7837d0fca1e1406f80c10af6135461c84d718d9135612484d5186d15ee61e8c6f09a631ca231c9dd216226d20c1c3210252049c0bd837503ea019c01284f70032118c4a381832196199c11b89490d39060e1ba817b08c619442bd81f5024e04a427b80951f3e43f403380250032251c426881b11861ae40c192df0c5a18c44a4869888c721340fa837502f6049c09484f70af6550c0338fab19ae0d84461858d0b1e243c580846291871a6c82b9053030521360fa837502f6049c09484f70af6026404e824d04a245fc87e8903109a0d9448795150d36230c852869e921f019c2c6829889ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b145688ae703fe2bac55b8753074627f42c7849b15c60c744594ad195a249945764ad195b22b14394899301820e8c4fe81e908aa2b4457485db0e6a236a56ccad908962b12575cac51746112c22a8ad915d62ba25d1cae70e52264c7a5874517462b6406090e915a12e8e562872906f6113414c4aeb8e52264c3ad8ad087470e8c5624ae58ada4d62438d25320ad028609e81f50eca028480a431f85320c7c0438f7887472bac57481ff17462b9c3a8844b15a22b642ed926515da4aac438944507462b925d1c1ff1eba2bb45d1858f19d92e8e7ae8aed03fe163c0ff8663153a021c50b83210c9a2e8c1204f5d8e52264c0f881ff03062acc1aa86a51eb743245684aeb88aa2b9c3948993089a2b4456c80c105262adc3a281ff0e52264c874834d03062aca3b8cf9907e507fe0ff8f5b158a07fc3b8845515cd1dc63b88aeb0e7e3d74394899303ea2a8424c8ae3111e0d5c56884d321d22b9405c817d1aa93d765758f611eba2ada7b0c29303ff07fc394829883ff2ba40ff89fd1ec21dc45734f61958a3d842258ad89ec31ca44c981e915d61cec06085db11b62b420ffcac503fe1d6483b831b208e0694a5a41ff95ce07fc5628aeb010e0c6c80a849915c53d761838aa09eb70a4c55b472985121ca257dd3130b7e21ba513cafb144e0be45084f5186ae0d6c5a64afb860a0bfc57d47299ea22b44562829515d21ca403389fd03d623542278ad89ea31ca47a5c35715413d261828aa0907716f4853472985220a2455b41418cca17c47e683cb2002050441d94b08ad71bbc0e08728844b089c1128f9105c91556886856b0aa93d1e11c8f969e8b009414c8e690c813d0613f82989d0738c41308e8289573ba477584ab1dd93cd679382989e671dac593488191020a62793c5ef29b13c964d08b49162a503459e469da8ae3a6201dc03b0d39155601d855482ff00ec0bf41118076044278dc03b267d123601d848c9dbf00ec95644f7807613da0adc03b02b52c3e01d8b0e837300ec0dc471980761c62394c03b0e51251e01d894690a700ec42948d980762362597c03b165d248e01d892281d300ec0744ba780762e9a76ec03b1f711b7e01d86de871300ec1c444fb807613ea76dc03b2ad10cf601d833c866300ec198456180761582172c03b05c93b5601d941296b300ec5ac4ed1807653c2765c03b2b3138a601d8e28898f00ec263478d80761e32577c03b15dd3b0601d94da9d6f00eca974633807618ca754c03b29c53a9601d94be8ec700ec3b14d978076365a751c03b1eb9396e01d8e5a999300ec6644a69807629a268ec03b1a39061601d81848d7b00ec35e466b807619aa5cec03b17393a8601d93369a0700ec6814e4f8076393a74fc03b2511043e01d810e9d3b00ec96a45cb8076172a73cc03b245939b601d92bc9cbb00ec9134d4d8076353272bc03b247d38ce01d92729bb700ec8dc4dcf80764ada6d2c03b21fd34ee01d8d3a914b00ec4524da1807636826a0c03b1a81362601d8f509ae700ec6ed466f807619ba6b6c03b1b9d1a3e01d868e991300ec6444975807625d202cc03b00b133a601d8ce881cb00ec07248b7807622da45ac03b116922b601d88ac80db00ec03648a78076229a2cec03b0b39228601d88a0909700ec425483b807620ea3ecc03b0fb11ee601d87b88f4b00ec3d2478980761e22397c03b0e5d1cb601d872c8e3f00ec38f471780761c5a34fc03b0d3d355601d8fe28ca300ec3284609807618222e3c03b0b8d129e01d84a687d300ec1f443e380760f8a1d8c03b0761019601d806486a300ec1a841e5807607926a7c4e724020a3a676c3212a392a76676949b153933b618c866719da54745b08d4783060da2676c23121952a76a5d8a9c996307d4a004a9da196019c1b64a71807607d438f86c4949f423418c86670ea2510c34c8f17055e4b1a3adc1ef0bb603043ad9044944b1c6c6d24a238076075c13c9412929f0a1c54e408d807602140464945941e0be4511468b8d1653423b2c03b03ea22da393c03b02d201ec7d0472180764a12362c1f522691a9e01d85410d1a1a1c2bf884b24fa39b22f3d2110ece423a223d4cd25150de601f928086ef00ec85743758fae10fc27192b086e7001c3da42d7807602320efc0070b99074619d8f4e82c7393478182631e61031601d8cec811701d40b1408181fa3cb2021c5e72b2100ee045821705ae00ec1208081018a44ca01dc375007603141da808080770204020803b05ae077c0e8837302ca010a1bac0c5292e020216bc081018a47a212dc39901221d920ecc945144a29c2062c0810116085c1bc83ed07d60764062845708aa2caa128c4811b110316062872701020f840ef849507d6094401f8081231647447e84251818a1c9c04083e103be12541f5825123164afc84f894e84a309440ec80c50e4e02041f081df092a0fac37892bf231509468eb81d984a2020489b81d103b206a4953808084a309441b9808107da0fac045821704820314021425181020dd40e883790a96427c72e86c4818b019c8e2808107da4f940e881df02ca0c841f5872106ea0dcc30a909f018a0da40d28862818b1c841ba837320420942040c08105ae35b2040c0c5010232c2062cd470d4e111c12d8d4f0066022c2a98d73084e5632040c25b05ae022c6a78061042e0ddc1b98d6d018a) (ReplayFast.packedGroup 6 0x359417a43118c2a0c4233cc6150ce519a602b93a88b071c3427881bb038e1c142778c4f13d6236c64e45098a7a492227cc4f509e651921fec41907f9124e91d84fd0fb111d627a8bc909de2f3c2258bb8881b095433c87890a42149c09d902486733dcc72f8f3e866f3b942138ef0862303cc17a42d1a43611d20b3c00f00324ff208ecb3318822dbc1688ba080bf07bca0c405780ce015c22a92650b9e07d402f8129040204742c68167225a0c4410395431cee341c7cf81af089615ec03b878f21a20cdc1f08b188623059c033805f023a04a4093805708aa3aa4068833906220a6219cc057010e017c0948127023a3aa40688067031a16340b3805708aa49942e781f51ca63b54062852728c1059e02f81a5040e015c22a80670252049c0fa811d0316059c0f2411d80be04a4093805708aa49940fa8067004a077409d813d1e7a04740d281a10a12081c388829906d2112c6a98d2b20c241bc94d411d80be0564823820100ae055c5ad813b03ba04a422a926500ce0a6408e8fd10a361514a389575197e2d2cab1857b19ed047603381f500ae115409d805f02b2055c823829904022d6c01281291e7a04f409c81dd24ca173c19c94df1e4e3e74ab08b01081a02a408e440d80be0564823926503ea015c03384550b9e08040ee8139004a04a479e8b5b0532394c19cc4f9014a09342bd83379bea515c0b1420180be04a4093806700ae11549328025213e194c90b94ef214a465c0c1844b09fa068c0d2840d236a526c9a382010272055c50d84932ac209ec68142019d52059e068829880bf017c02b8167070e52d20dacd1902f2160a0b3d11100bf059c02b845524ca07d40338087295a05a410091c7047606d4225805f22f202a419b82c302390cde09c94611c6e0eec732411d969a2c541ad8f2480bf06d48c7805708aa021ca568201027205a4033823b219a0a640b392650b9e052c0d38f9700be190497085b51c56245465c851480bf015c22a808702d2019c0da918f034e3e5c1a481f509fa112c11d91c7219a080414c816724ca0cdc13d8b5906a223dc033814b00be38449a18ed9009232e474c8ee101f604720dac05708aa021c100813902d2019c11d91c706424334a56816724ca173c0fa87110e2a19040da83f32ac24f0428292030a460d1c9d994610692017c7089523196a280c34e41b580ae1154033808702d2433438a8641040206d46549178836b015c22a8067010e05a486687150c820a6493281f506d2354c01f8505220d059e02b9265073e194a09bcb33169a2d1459e81b51629017e58a8b33169a2d144d080cb16ad015e02b8239067207d402f81dd02ce0694823805700ce01349328f8c80bf017c033813708bd124e0338025081a095450d41378526017c93286b880bf015c03d83390a0a124c02b81f5019e059c033845103aa1394334926500be060c35e81371a321d541b44137834e2c3c93a905480bf0ce428281f500ae124c0678167026e019c012802708a219a402f81a7161e026493a8a650531017e19c850508a2499402f87bb92261d56143925880bf015c19c8493019e07d40b3805f08a204ec93282fd17fa1d542e78fa68eab015c19c8493019e13940fa89fd02ce04ec17e85050fae38dc799449380ce0094007801902723aa44ab433980ae01d402b81f500ce1d54249804d0a121c54a9e8207004a02840678167052e04dc01b9199004e112404c8880819f019c012812902ae1d92026c1f500ce00940ee804d019e0ce2249c23900ad0b3e033802500f601d43b2405fa266015e0fa805700be0b3ca0594ad20a2221c28b8d72859f07d403380570eaa017c21e953d040e49942e782cf0ada124c44687d3238204f42c694ac892730245dc89bb127a3012167c05f059e4b8c85f8240859f508402b953d24ca173c0fa80670eaa017c222843d0a121c44aa18207092621f4883888d02b21eec167487da4ca07d40338a6924764bdc0ea813d02b254a483085231ae5124e02b95432a7a499409486531b6a21f202fc05700be441c0fa85090e2a019c3aa90cd089252ac940803f2a7a49942e7813720a205a48d587112a86124c2658d391ed621f62e78c1b24963a647178cb51f11124e28487150eaa1124a9e82070242401c28c85271e89017e02b91ab03ea019c3aa85090e2a1c44a9e8207004a049c09493a70892124c968812110fa1d9450a805e90fb502c09481272a8649940fa8067004a075409d81591e7a0bf479d81af20c23b5c8d244938252019c0128127274e11240fa927110fa102479e81e480af13944de813d00ae124a4decaa106f613942689265182626f4a108b5f155926f65508067137a07bc9328c1d0306293c5cd8b69235e2c9a556c37b00ce30744de8c151f1a07bc351845124962bc2550cbbb063605a40d2904689271254aa3957b2959015e09e8067004a07d4a558ed1024e04a40c68057274e0614249852320e523be9328d248e5f0a2c115466989ca019c01281f5027a4054477812702521cbc98c93a7092641cc291866926bd27f693286529327112c1f283e71b250e8e137872883ff0e8c4fe8ad103fe3d2455b493da6fe451a0ffcad105ee500c0ff8ad105ee0e8c4fe8aa105f62ab4333899315ce24f4562499395da2b440ff875305ee49d44898ab30d4a0d243948993074627f40f48f5a95a3)) (q (ReplayFast.packedGroup 6 0x1fbca3b43e9813602641f4411f823e3542252ccaf1a66348c27c8419000508d60178035195d047e252811f0a76142466381a3195e35ec01a864319a213cc27788e528fa1fac3f88ccd1fe620c425b84a1203e19fc21e8cbd198a169411a8cb68a1335ec017932b08ce1faca3e8ff309f214240d18d231b1634a229dcd7b012632cc0178467047e521a284c1a31a41129608f81a3094a024c69985091a460ff43d392d28a1335ec08f80ef004a00dc04d921302223484694893f0a2649541f88d30894b35ec08f80ef012613cc277803511ca51f432187f11062128c0a5894707e237fc6f7823f02223782233c4f309de4cac0a79282847f0ff43d3887a823f3374080c101047e109c08f8bfc820318346a881011aba119c252823f012635ec27786c30852098469f81211892267c62141018c1a35746a8860d047e047c6bd87cd0a1213cc8f49133020237bc29d8ccc8a131ff43b4883f28f61424252460d847e047c92745a589ea13cc996453ba39a375211fc093047e372c6bd853b1bb2183466985131bfe15142d2460d812608fc6e5853b1bb235ec27a84f309de01241e187fd10621284251867b029e37fc9028d328a77024c11f8dcb0f9a14ec6f245a5812608fc8f98dca8a77024c11f8dcb023e02440498d7b09ea13c427984ef076614cc2a28dff0cf6128441688311fea2174a428404847f047c0498d7b0a7e00cc16d8de5047e14ec6ec423f812635ec3218dff09e613bc96c87eb0fe23fcc41884f90942334c33f823f1b5514ee27a843d181514262149476823f047c0498d7b0a12372c1f083eb1bb237fc289d1ff0a6e19ec28e4509823e35ec27a84f30a12144c6a883eb07da375c668804907861ff43fd8769100e11c46f083eb28f637bc1fc81df085237e2289c3e107ca3722284c50907c235ec08f867b09ea13cc27784a1105a3fd42388dbf240609846c145099af6355c33d853b0a3a47fa252cd5d1ad20fe46b1411f9af600cc321811f0066024c6bd92d90fd63fcc0ef84271bfe37641f884f919a5077e27781db0896310a0edc4f51865047e08f8d7b0a7e0b6c019809309ea13c41f292d903be1fc46ff8de1107e109ca3b843d03b637e20efcd7b0066190a0edc4b7186d047e6bd803328fa024c6f885090fd63fcc08f8dd507ca190c6f7411fa3fe13e46f783f11999024e6bd81db023e12940ef861504ba0f3c67184f309de001c33985cd19c219fc2d184a119e620b47fa809284bb13d42778457089e31820efc11f04ba168c0ef833b89ea13bc14a844d08aa30e405789d284bb18546bd84a5067614fc16d85cf0d7e1ae46ef86f304b912962a4811f03b635ec1f083eb0a261ed4252451387d60f842a484f509e213cc27785a519e2375c048867b094220b44178ff510f2024c2028d850a2647c435f90b48b4b15248f984f509e616948ff83c3009233422d2c7fd0ff620c440380930b4a19e46c645a589e613bc35e44a589e613bc6f08dd10cf624d48ff433b823e13d4279800706760fc41f28cc11b7a01241e187fb100e183482c900507d3360c0498dbe8677076c675811f1af6372433d942f023e13bc19d83cf0d3627b40578c528677047c27a84ef052a113c2e78c6b0a4a31c211bcd7f046e330215cc0f51959047e15c90c703b635ec08f833b0a7e0b6c66e433b89e213bc6758dc7083e51b4404883f09b9047e6bd81db218e0ae40038373023e12941f484f509e613bc19d8d830126202440288311fb212848ff83c10cea37242a7921e8677169419d85d087d31294003853f100618cc04983e919c118ce27a84f3100a3fd47ec87eb249a0f0a252cdbd100633c208fc605000e160c15c811f218e076c6bd867d0c6612946e1947b1042201c04983e91b05129630280070b0635ec0ed90c7023e0ae433e863319d215944018cf928f6129441086bf100e34540498d4919c119f668d880319b1181630886e70b9d160e3029360894b35ec0ed861f28f61da440e87f110ee4cac85a858285730dcc6ae425d8ce636c412e8d86823f431c1b981db1af6047c15c8031094a36fc321c4f309de19f2252cd7b03b60dcc86382b9023e14dc16d8d5087d3185482c42b9823e33ac67980350a6e479c30a883f10ae173c35f82b919fe072467382cd0cf6190a08fc4f309de047c6798d010a821834455905926c21684a5e8ce107d219d40498ce31012054441884a4823f1d546f0860d0a8222ac9b085a1297a0fa433a8da70596047a3aac755100714fc16d475581223724306854109ea13c48fb88ab26c21afc2c985a1297a101433a83e91012368c42b82cb0c851af633d84a08d7313c427788f3084a20f234ec80323fd19f649792d8823f13cc2778151094a20cc08f45839a0208f465644df8ea215e20edc0f303b50cee27884ef24ca4bc463f42b989e213bc20b84da83b718540ed82a9815216cc2e781e38e1a13c40dd81c70e0a13bc93292f1193a400c4f541db8c2a0cec6bd85a31f06347c905881729064a0480285cd0052173c3d985330d7e139c0f1926505324e4410f822d0572076c7538d1b101636420edcd7b0552137c69881db1b350aa66bd84ef1c2232f46578cbb05522c6a26fc4f109de22243f887ed10ae20fc7ee84df113a19f46d4433ba2da0a2c35c903f1aca1a7458985cf0b060cbc19d8d4e8d7350ac145916c8d3b) (ReplayFast.packedGroup 6 0x13d42778c3909861122289c09306de18ac0e2811f09de13d461c906b09220cec862871d0a261724224451381260dbc315906b023e13d427784c31871071608f84ef09ea30e4049836f0c5641ac28985c901260dbc315906b023e13d42778c390922144c0d28c5509a20cec754848b028e40042248fb115aa1794a4e8c51038a2e922e4c1dd088a01bc329451389220cec978436f8676047c24884ef09ea30e41b7849709870f2c6014491823e13c42778c2709e213bc08f84f518da0cec2268479189d123e7ea810286bf005466e841b084a377a08fc33b09ea13c408f844b08aa11e461b835f09ea13c42728c3688f3005466e80930836109c2128de5286a377a08fc33b002a337423c841b084e10946f2811f1bbd11e62788c0109ca13c4600833b06bf40f49d9433b81260cec203835e8813015c6884407a42e463a1afc33b06be1b3427a84ef187210f4220843f06760d7c366836f002a0e9404984ef08f246d426084c30812101c4a0849110de19941d893530072123a248c4ef12820dbc04991510ca251542a1848f93ea300a23cc43d06760d7c366836f09e213bc24784910e3607542658c7e86df13cc2778c4a86bf024c2d183930a8e0d7c315906b236a144c26081c11b4217849b0435f8126168c1c9833b06be0dbc226870e8727151c37086110b910dbe049833b06be10fc1b784470b46151c1c986ef0daa07046d0444789e613bc61043939a7a024a1afc5a30a8e0d7c2e8436f81261144387433b81260cec1c9844b08a2111c702836e888f337400a8375884e2ff21b7c093067610fc1c985050e2e112c922836f06ea11e21c9c4f309de31dc19d843d087e024c922836f002a33748c694b12a8e1c4c38d904d124607041c9842710dd0e4e21f809309e213bc23c85430726101c63f433b86de024c922833b088e0c348c694b10c4e330c8268e528677111c25e84bf0676141c28284e529fe1f5c246433b8126005466e84f509de4ac461c83e5084e11e437685a30676528a23cccdd002a00cc6f88d9d1bfe040c83e84da888f13d427884f318d21394635436f812613cc27782151f6218b494f8447248a0dbc008862308f210f4225918518ed11e625f8411061a146423c90f88c47024c92284f509e6188c3b38c0c8c47024c92284f109e613bc21e9185183e1394610444781263ec494f84f109e6111c338919d0d72188c60f46718d4e024a223c0931f624a7c22380110c5a1af483586710eaa1a740498fb1253e111c00886bd0eaa213449486cd09ea13bc61c475581263ec4316929f0d7a4fa483546cd802a337421384251bf91af627884f309de467435c843d08961af2223d29f0c5a111c94583650306194a35ed18519251ae627a84f109e61d9c63446a78d4e004404f8aaa8d4f18b47d8906b0ce2051c353843d09291a9e958869d8822485c6a64623887a46121bad2c7224e0dd4765460d80a64562289c62b199514266cf852b0d4e52f20b6c5430b4614248f2868d02da1b54304442b89ca05f40fd81aa802b3544289809309ea13c427984ef0a96005426886230c1a10ac6138c0f184224c4a4f817d22ca42240d583d323c510ae26892cd01260f84215460da59a13d427884f303f606ac0be860d07c2112c8c791a918d1188e26880930c4607ec0d5901d0896525a311c0930a960ecc3e684d1259a024c215c54b085612440379350885713440d8834919ba1c3427884f309de324c6258c6b02fa10a4226844f035632544f381f9284a2fa200ac5130126152c6b494971f960f8400880150d3a188c1fa86b90d8e10ac22584e5081d10ae28980930c721c2438284f309de1af464b83490d9a204421546c7974e52c46b0442b89e613bc6258c6b085611342dd8c948d7b337427984ef22f24fdc24889e7015e312a35cc0930dda1bc495d8e528c47024c27884f309de188c37892f124ca45e42488c928c47024c27a84f109e61ae43278d610c522e9c3c8876d0c451ae627a84f109e652c435c862309d51ae6049817d214a133a34ec0931f96004ca8c84e712d519f630a86328c8720043bc8afe8c671bbc9364623889631a2306d497012515ae1f095668a77427c6de42378b4a13e411b45139aa2427c0494473a3fe13e466841038c46040c23945098b4615ac3e444db8a720eb21dac53928fe51a215cc69d25d1047e04981018dda3492049c10119ba0ae40498fcf007e35ec8be83b507c2142426d811e8a1334c42898d2089b7355c233c4f309de053ca3784f88573024c8be8fcf05723fcca0583e108ce5244668446781260ae47f9940b07c23f3c27c8dd723fe355a1d3c3e128150ae642c8093007e3f44299940b07c23f3c6bd8d6f1aae19ec928411f99a2144c6624093874e0ae408f80931af63544017853b08ce183428494831bca105c26d460d823e35441d3802f0a760ae4233803d012637f411f92811bbd136e6bd853f075e1fc441f809309e213bc28484db0d8e06846dc4467823e35441d3802f1af6119c0498d7b1a5a142469943a78572047c08080931af60e9c6758dcb1b8e33043068b071b7d183620e9466874f047c6b480931aea35ec29f84230c8620fc3f883a68573183407981010571183608f81010c1a18ca284c53f0a111836017860c8c87108ca3b463381e633aa306c0f30a7735ec29f81010126341467f85098846))) (q (q (ReplayFast.packedGroup 6 0x1574921405b80b6006c01e8189032a0612080c4f309de047c25140518202000c00a84f309de35bc6ab8d6307ca157411e8cb3005e047c25184a1029619d4028921f0ed2068c6ba87f1248235a208fc4f109e620b4418881d0fe211ac28683ac8203005408080ef02ba000c00a80ef1aae0f9c306411180ce0572080ccb30a7213cc277802f075a1fac3f8881d1062128c0a58051802a13c42798d6308da03e46f9400380a2000c080811108e63fcc3f5811f199a22246f7411f823e04440808235000611cc7f987eb09b604440018d3108ce334208fc015007a46f404991b50c5641ac1de801500ce483c8a880250e261c6c33681a10346194c0c492470df504460288d63002a03bc0888015006e342c086815d025504460808003057235ba080c003020200546e491ff0ff6201c1f481110ff23302088c101002a000c6e491ff0222068c3218d1a82230404001809300a2370c31583bd002a13bc08883f31982119c08f8d1b007a41ac8da810d05b204ac0d09153027a46ac0378495293a44345b541118202000c6e491ff002a1fec40383e90ff1000e04981110006183c2a181df8b06474c2e583b12895000e0018d74838b03cc00a4111800635d400180150152183c08891f704ba078a088c70f0125000e11e80028093005469181111a59000e0808015038a000c660804909f220043bc81df1b8e068c11f41df820200540288dc303be119c20e8d1b1b7e3e04049862b0a8646d426083b10ca9000e0e2805100060aa416d842303bd0aa629e802f2aba13e211bc7eb075907162d9856d038a08dc20c84230a7a014415482db802a33346678111198d0aa601784f9009220043bc885b09f23fcc3f58051002a0aa46f593d1034634a2154c4f91fe61fac00a93d10552377ca418d2c8553005408881a3094908fe6a18d1a846f005430c80f3004a040404980511b8618ac2a1801508ca117c844924b0e96124a0e2c01501521c3427a81bb038e1c142778c0317f611442298c0513763f7c2ff400389ea13cc29e841907fa000c7fa83c30fd6326208fc015012603cc30a870f05510406049854b1f320052028c101002a13cc277811f103e3f6441785a5038a08dc68d8d7f08ce330425191ff006e03bc028814b1b920fc40444237823e207c7ec80150126152c7e791f308e5071640f8fd90202024c84f91ff046e372208fc10109ea13c4279946908da11ac00580f90a220f243fe883109e613bc251814b023d05b68b08d0e823f00546f98015012647bc68d410189ea13c4279810108da11ac002816c820313d4279881f0ed23f643f883c10786142c926401582020d7c16d8cdd002a00cc27a84f109e6047c236846b02db002c286955d0785047e00a835f05b6337401984f509e6207c3b48fd90fe21ef41e0410186be0b6c04981c502da0404283833b023e00546948467057233346f783f10a8608fa1afc093038a05b408085070676141408f8015074a337427a843d097e12f403688a70cde2c5c4c98455286a0d7c6948ccd1be2053c2138a5e86bf024c08081c5087a05b425e85050a0e12fc036866f08aa50d408f801519ba13d41af8d33084e30ca1afc0930202071421e816d097a141428384bf00da19bc22a88a7286a2c5c00a8cdd28d651d42138cd285b7024c0e2816d0202141c19d811f19ba00540198d2105b637541da8dd6867712dca7f856085b700540e2810119ba024c2a1823f089611543878dd9084e076a11fc4f1182a04040b681c5012613cc27184b712561b1c609416d99ba005408f816d1a5a109411f8bfc82db337400a823f06ea05b211fc1c50202024c27a844b08aa1c3c3668c3282db05b411f8101012607142d18393231d08fe66e8015006613c427786cd1bfa37fca5484da82db07140808015012613c4277816d0d9a08fc6fe416d8b46183c3e4816d2b1e00920e2ccdd038a0d7c16d946d1fea1fac1d4801485b707141af811f002a13c42778ddf1a4608fe26e883f0fe21fa20e2c101038a138c268801519ba0b6c20d946d1fea1fac9528cdd002a106c0808033012618e4386870909ea08fc6198c492262114462242db82020714271801519ba13d416d8de5084e30cc228844b24950b6e08081c509c613d4aca8c0b0202071427184510b9d0716080801519ba024c27884f3038a106c2138de50a8e1bb463a82db1bc6199475b41c589e23102080d493023e00541d2870d09e206ec0e3870509e613bc08081b1259a0d240e286cd189e312c0be8f1b035627340fc8475145a1f943f1878510da300c22683cb2a8a31420e2c11f020206c404984f109de151c37785d11fca168c862835f189d0406049810103890b6e37688a4838b07142778c16838b13c42778c7f29261134268801519ba024c31c870d0e1213bc27381c508f2314462a85bd1bca44c429c82da838b139ca49844d09a213bc21e8f65023e005404986390e1a1c2438284ef1a66376415c8c870bf2322a08fc01519ba024c27a84ef0676047c0e2841b084e0d7c6f285990a8e1bb46ca81a51e9a36c41b78ba923e20c9c6c3436f823e0cec0e2835f0126337400a841b084e379437687cf09220dbc22383d3889a173a1b7c1a50382151c68484cf07a6125a0e2c09306de18ac8358491023e0cec27a84ef1872071428990ab03aa130c315906b0e46110c24a44c383ae) (ReplayFast.packedGroup 6 0x2640ce87f926da08d434783510d020904331928d05022dd2108c7472012039423e89b90c96083c0c1881b0d620704326926504223ec49458d11214636bc788803921ce16a473292b084230394325817b0d620704326926525e6084434790e70bc21182108c0e502f64bcc44b8747201211f44dc864b041e2a340c186b10382193493283112a3a199c16f411b944e3662072c1c10c9619340729403023608440d886d70452088c17a83118d0e171c4a98eca85eb547412086671ca60b9e65f8a628447039493294030236084412e8223047a43d4117892d05bf36645139010845303943a3811b042209740d88223201207040fb92f31f1e546412e929702f21b5c32692650512094c1148723223616c425f844f24dd08a6325864d0e8e566c1a8858f21ce4ac2111cbdf059e4eda108c11b01ca0704325864d0e8e08441118067025208a436b83511cd2178436e422983821c6466b80750afe08a412042238422046c0e0864d05cd084694f811b01ca1d1c80481c10c9a1c6c39186652236198c343910d0cce428c0c68199042234443d281dd144653fc2d84211833206340338127025213dc00c951715de0904115828b197e16c458f840b08bd046e07281c10e8e046c0d1910d0df61ab4325864d153e566a08dc11b045e046c07280f32806070432682310202282c14c836d1e8228541118719042233243328169147d046e08d80e52806070416f80f30c9619343a382410d0e228414c8a9f1cd21ab46a685b085bf046c072864b0c9a0b7c0e0927d01da500c3fc8095153e040479a42df81da148435687f9160e033470386dc823703948ea929504ee026472787f90481039618e82df01ca046c73c929482371a4408080f302350b4e707825f9b6e32d4100c25f1d11046e34481c10c9619343a382991e8a39a41008cda81cb1a4416f810101520c7419082f70e8e40240e0863924ca046c68891b51be6062401e81952a36041c45b80e5017225fc99c8d99277e1f843f287c70f0a037c4bd835705a50b7e19086890382193416f81b105cf23843b08e5285bf0704325864d0dae1a3c73493751ca50b6e0fa82cf25461952001c0030edd0ae6001885085531b9436c835084bb45e437892cc847f07d446c845a846b0ec41bb42018dae0d420f1d2cd03ea05940d581d7059d076e0238553095d071e358934a838b512454d404f809e45620ddc1290ec906162bd858b07b905b608086290cad040eab1857b1dfa35e426a88a92b162faa080c29502da243414a864d004a192c2f0874f02021a241f1816d0b361f0c34786af1cb61b649308295004a178430a81030a9e0c5c11681131cde025c33a81851b6e383c97f8cd50dfe4be419c8b08830b0a540128455219e4bfc6e0416d864204020aec15902be237a080d0570201040e117815d1cdd0406326864b0e9e0a5401285e106a2198c34086150202381c14a8b070fa61cbc72c41018cc603be14a80990fa61fe46978e58812705f4a2840518fa64ea4a9282011e764ac2024c14910a5005619e82c28007024c6b78051009200d407784f309de053c25188310fe20eb429e8003002a35d41f2831081270124049814f01df32cc11e8015000603bc0ae814b1ade024e0248051006a13cc277928309b5000e0018d5680a3000c00a809300a247bc6de40519aa2005408080928093000c00a80930092014468d8d210203152c04bc3e10ebd014600a81950092014400a810100ce009404b818900da403a04bc0150126025404b89031aaa3ec488a91ef07d2370c2478d908203014400a803d012613d427781a31dbe11142038c6080a3000c29d809280930144024816d03f6040c00a803d012618ac8358101004a0434204802682070054049862b20d6000c081871e82db0054049862b20d604040c2816d039a16320c2c015012618ac8358101004a043401e93a7292505b600a816d03aa352a0b6c0930c5641ac00181e50207122c6ab4101821a00f41b88189032a42e481a814503c9012600a80f300a20404657810302da50bc69981bb09a2061402441bb820605b4a178d33089634b421181da82db040c0808caf000634841d2801509ea13bca46816d1a660f3c4d281691a2e055497883d314dd05b6a4980031a4213cc277843d0796348c20c8c4a82070404081816d037652b497341bb820232bc27a8c0b0006348421e84511a460bd46998185a61e1e9c1fe416d8e1a13d40dd81c70e0a13cc2778c21181a26fc2288c2311b62ffa081c101020605b40e280031a42024c27a84f109de303c613843d0886348c0c2868e838b13d46058101020605b40018d2101261c3427881bb038e1c1421e844308a2348c34781851382300446d8c28830b014425c8d2d082e2ff20b6cd31195e13cc27781691a2e05543418a5514b2513c52e4103820232bc01280031a42024c27a84f109de150c2ae83e52a2608ec68b815514ae29645289145088611441d8811e820300540018d2102ba014c1f38037004a13cc277911900ae3084958844519110146001801509e213cc27780511a5234840e2810302ba052c08084a3000a0b9c416410380a234a411a8caf020634c408081550476345a081c051195e08d469481010206055468b415d87ce014c9d44103812613c427988890fd63f1c40e846d020603e4689939d05aa0b7c0b6411f8a86)) (q (ReplayFast.packedGroup 6 0x1f4c0ae8455089a0f9c029809501ae0a4c08a8e6d11ee1b7c0c283df0a46153c1694185a95a051c191411580a60f9c1f283e1089a11540ae83110c16186c04a82950fa6035c1e78115030a06740c8848d1cfe0b9a0c2d4ad052a0f3c0c24335a1c61e7208ac2950fa60f3c1ef85212a760b9a04ac09906220f8414a83cf07ca182c0ae845507ce014c04a85230a9e15941e8811505a70b4ca10918a822b0044a5584c702290b4e14a83cf278248ec3e985f5039a0524a3082d3034e0cd40e993432a46384492f8cb514050cd61548652812b0a4c18883e1052a0f3c1f293c10fa6057422683e700a60f7ca568323013202540a38e6d05a50c460ae8455089a0f841f38053052a39640b4908f0622004404d828b0bce122c263861503090c4622683e107ce396484783e5212205740b4845500a60a5430a861b0516179c06b848909163324171818485c337ec2c58a0302a228c20c2d2ff10dd057622683e7052a00f40ae8e59016e423c0ca871f09160a2c2f34115a5fe04520aec03d052a02dc02dc09502ba2382029c05b089a014c01e819503120a048ca818503ba056476f4185852a163202dc6190e9e0a54029805b05c60b8401e86150d2a498c08081a3032a06240d0919718b64ac422292f7067a0794ab18159052646f4a50818480b70094331805a85c300941f08fcf0ebe15ac28b869500b7016c17042e7a7820b4a029c61900a60f9c22682e72a22258459291950e9e0b8c22a83110c2a4f0417b81010c720c7416981a706d218044b892ff18822f2c62192791891014e14a82e706222c9430a874f05c20b8c34a92630202429417b805327820f6c228831d05a6069c1b4860111710c4604c8311089a54444b0810129de54ea188c0990e9e4b2c17083510b5a54ea17ad31d0d261b047ff42e7852a1f4a029c05318dd0b8e6a6889a85c31c6c3328eda85bf472434d42db9c623a5c2108e8e855b306c5b48b2717360a7477042a7883a390a12bc295004a0da451292de84a70bac0f2422184421c92127c53f075d043e108872d003e04940874113852203cc08941979ffa3aea089c1130c5a360403381130512065c19182e1225603dc06241978026394a089c0130c5a1a243a38317056a044c00f878c81ff0fcc45382528027093c31693110dde004c01d912701fe065c08e8253810a0fcc07b80eb089e01b4a8381e4832f0d948ef4013849e18b42a5819700260ad20cbc62d0caa199c18b81972b35093e01d86f10dca1bbc08e9395055508a62878eba842b3d7c7ac8e270cb63a6a009c0131f95065e2c79126823b04743168365056e0acc00f86e50db20d9c932819705c613ec36f860b1ef5065e08e83650c5a0adc00f82b300263e1c94f803b24ca08544ab94a6824b09e4129411da4ca00ec08e8f870c5a0acca53862d023a0adc0bb929f2476346208ec11d0a3218b440d86b102f6065c12781250451093e0fc8287061e38a2114c229007649948c541db83b60eb2114c2290076065c19182ad0c5a11ec93292f1288e08d69f492e68453065c01d87670645065e0bd86b1103604742a18519007649943168215280604948b38197045208bc11a824d049e4bd415a81b31412004c8c58e2d221a3324808424f827e45749734235903649946f482572366007c57b82b48453500c65f824105320cd43a482e90447182c1a84197821604ac4708039054d04960fa909512064a3208ec03b22d1039636a86e101ca0d442ce854726c1046e03394050531039631385470caa00ee326803b0daa1bbc0e080e50b8a446c2ce40eda26e4a9c0d840e58e8e00ec36a80e5046a1bbc0e0864d0d1e43d432583510cc6523c97894150d02352440d94030dda4994076913702363ed477e411ba9aa2fcc7db88f105f22dbc5be84d316f503b60e083510cc6523c0d88faf1f3e427c16d8f071b81039601d864d26c100ee325864d01ca1bc4076811b045200ec190811d024a1b740fb900d044617b46ed4125852a00942f0411d81ca0d9408d82110db2192c326811d0bc6381a08ed2f101ca1934325811b045200ec11c831705ee0d9410880ed0de20d2431c86dd01b204944468ec30b6a32ac08e41258c9a192c08d822901ca1b740fb92f101da0d9c01d80eb193e427c12e929706420bdc2ea834924ca366499c81250b7e370201dc0e50c9a192c08d822906ca1c8c07686f10db20d9c3a392652b3600ec2e3858f201a4bc4a4b888d0659046e07680e50de21b64347864d05521d1c11a8197052e1994340836524ca046c12791f5111a3702127c2412776446c17385b0823703b407286f10db21a3c32682a90e8e08d40cb829706ca1a04332836724ca046a0cbc7470d020d941b39265032e062c16f8067024e04a427b80252236545c32882411ada093c14585b10816118216fc00f0cca0b7c08dce7502364f8216fc6651d561e9488d81dd0b6209e43c4400f801e006400d84f71a210a06036951081db0394325864d01da08a41548663050208bc01087f8850303943a386d90c9a192c0768229046a1a3c14482a904de227c88d81a102d232fc4c385b11cda2f3494040ed81ca063c0cd86d90e8e0a0411a868f0d0204046b686dd01da0902140c0e506ce192c32680f3004a178414c422984de227c734422380221dd2108c27b26e903963a380e5151a206c23e86b10422) (q (ReplayFast.packedGroup 6 0xa4195404f82ae013a195c025274e04ac167c157059d040601281010db90ace01d94ee853b033c04442798a2e148c331959a849f412c0188f9707de093c7a3904b00620b7c7cb424fa09600c41f68f96806338fc0188e8a832b004400c88e122690626a5693ee81df0d4482b8d030d3102c633390de811f020c33c9010810738ec9c381891dda38ec9f08615010602c477284251d7e023c2e786ef1de623cc3f58ff5000e18542e786e90f6a17347748593080210cc935816d080d02c62a4833d076d020e9f08615031238ec743808322e625245fb93c90b9e1ecc3778d3b1dda384c774841f259a0d9483680b10ed60acc17482408163053c5074083a7c218543198ee51c76062477684251d7e023c07780831d0e4f84779824f10ea1fac3fa8ed31fea1dec05880d9032a1ed413c41958c2a146c0ca42799dd247e425489b9095506562e7836706ca0db415940efa7c20dcc7728e3b1d0e06247d681951de61e8c3f58ff51d7e3bb477488dd10ea3bac76980ef122d065633e93e083134f8400b8d2481e31dcc3f59463015e0eba032c6a5053a0d4c1954027838202640c4819501e2009c672827900c911ae67b869b17a9106620c932a88cf3bfc73e8f2c88b7411c3ab8ca6888f07c42ee80bf1496438c139403782d207041d0803712ad106e31680130cad10663fa87791b65105e5d68888881714ac28f85cc880f50bc23043e3a45644ec26d414380ce050a0afc38725bd03160ac815f01890ade00f8b37056d07262c78afc802f1bb41f1869b0c2a1bcc0e081c924ca4b9c9f781f50236405409e8075002d0ff659f90c316a50fa661f80af1f650f8e30781c90dce1b6c30485412466183c932846507c6019c51d87b887c7014462d43dd8b9e199c6e78afc87b74b241f943d3812a0fca1e8c61501a6431a1e4ce55213622c21e1d3e103424c721e0c44b18c50ed601a930487631cfc39c8ca487533a0c74b42a380960a8c6a143939e62107478f43759d2637b4795430386a20ccc3964015802a2c0a172c2cd1d2d080e2e684610b4640020b6c085089e173c17283e502da080ca8e416d81a6173c07980070b9a168c0e4830300ce05b2181d42f19f50b960e480d3010a0fcc2c780070b9a168c2e7830300ce03cc0b6c16d1161034e33993c917ee001c0e4942f067a0dd42308b8d2792173c8e98b770b420f845fb900101a60b9429587b322e60faca4a8b2b063a195467a42e598be0b9437086e9051d0dd619e8b770b421ecc9e49173000e0b5c3478654867b0fac8b985cf27922fdca17833d171a500c505433d87d645ccaac87b30b9e4f2403380f701d60dd43778d3b16b60cf4953816d0ed63bcc5a5867b1ddd0dd607b85cf226e07241ba80e500ce50bc5ad957886eb1ecca2f433d85d240da101c24105120d7a0e4c33d089e359403384d1285e16cc1ba8007039250d430285cf23a60704101908b1b5a2d6c0b6828900ce21bc3948b93111e3194643895d18fd0dd619e8085286a0b5a19ed42f08c2173ca1a833d000e17342c185a316b60f3c5c680d50db90dc6043878e86df0a64118870086bf423c24485e6867b29042e7433baa5a132219cc4d914f10c7e54b8a05111628e2189c0cf0d890c4633d80fd1ec50bd604d82e7807e3ac2171c32f252a0264293812503363a82170c51d0fa900ce019802f1c010b4e05790d8851b457465f425182da0bdc01d869b0427084c2c7816c842705b401d874705ee500c34c8667144106161f6955882db0bdca018ab082bb2abc91b8aa8829308e416b4115a036451a081c067010e163c18f878f20ae35b2080c5c512dd03be83481b2816f15441284093877a4002029c7150e46212c7be405180a6114c028405380a60a542d4809301e61564144859f1ca5014e14880f3052a17a421f84431efa08ec029409384760a4404980f3256210fc221805281271c54391823d052a14249ae82d70d31014e8f4823d08a617a40338053016e494c76280930c562234a588dc0816f4e647b78b6d1f4d024e2f4871d1d8a494c873862b0f21014e10990ad27c20554463405185120a5411d938d25620a54932938b26de195c7624049816e0a54024805106420c7430c80530e9e009498b860b045a39bc07781010d120da475e8fc50a96024c1f9926e81df012414a818f034e48ec05b8051063a0bdca5d86150c32014c3a786952342198484290611952045205bc23900a1024ea58862b2585014602494bb0c320a54931869b20ae19843318101052648ec077906080930a2c30c829500921f4c4ba8241052a185430c80492a2a415ca5d92630cc603bc8bb923b0d36040433282930ff22c1c0288093010e11541f684eb05ea243417040498472012422a80b706420bdc14994bb0c2a0a2c30c80530e9e0a5401280a907e600fc2af815d25ee1f4c91d92812232247c0a4885302da468437e84cd020505b6347854b02d905760ae93448093182c05b92b106421d3c14a9265231e124c02440b7a9761854145861900a61d3c14a85e51e761fe405b923b007e00f448f843b05cd05761f9854b0ee1012602994b1052a48ec3e98f8d051a0c4c02441158e9e0fcca4591a1268a463c5ce84cb1171035e39f805e812b186c04a82950fa6113444d809b203a0b8c29088f707be122445d828b10a5025614583e1052a0c441f2861b0c16) (ReplayFast.packedGroup 6 0x11842fa861b0c162f44052854d0ca61afc71585b51d863d5411440a5911a019c01280a50fb2031412b83df1506365a062cb51187d013e0078067004a049c09481b9274e05840108057009e027c95883f325321042027c067024e04a400781b901a2062c0d081a502b20584190802100ae013c1b2811b013a03141f992a70c1603a461f83e912220a9c72540c58c1603a49f7404f801e06940938129037203441908067004a4e9c0c581a106360c5402b804e814b019c012833b21022472027c04f0692056417b806702860da430d860b0c0203a41c080c51f6624441f484d51f25013e30a8142801f003c143800f004207d4027845b010e508412080a52422145c79183f2809f003c1498021024e04a402b81f5031613dc064804f284209049e380a48193049c09481f5031613dc007829300ae0324027c087009d03260078361280a03243298021284209048aa921107e60ab2064c00f153a526c0c58753050e0a4c01081270252015c0fa8279020613dc067804f92021942007c021001e285c01d88b5024e003c010804f142e07d401d8067030604a41b480d1059e405469c878f197e09042bd905700ae0a2c23280c907e604062a58f228193009484783e1129623a40d1876d1dfa162c3db404f809e07d4010800f04f2060c50b929f211a029403380c929de0da412a82410222394a027c1f50042003c13c8183142e4a7c84680a500ce0324a778057004a09044b7808700ea013c80789010375033e0c5869f0481032601d869702020712052c69f09d208aa007c0c9042e029402b81f500ce033c007942102d6405409681d31f6608840f8813518f62f745bc84b10cba0b7209ac49917ca04d45c0422197c22df463b81ef026b4c248d8400f814a003c02b81f5202a05d2067c0a51f560bf2064c0a500420902053c1f502d5029602b800f010e019c0128075019e049c09493a7014a0bcc8a993ee814b194c60d8b5f1de5003e093812900ae019c012800f010e01d406793a708b9003e7d5800f00ae07d480a93ee801f1e3c0fa901505fa008412080c920b600840338299197e3c9c1e1905b03ea1e3c0078127025213dc80a80e508da029405340cd80ce009411040c980420a2c1d78d7c814b2fdc58f40218c3211bc043858f284208ec1188021280a049c09481f50f1e13dc03391e1019a405482d80571f663df417e80a5263a026480840a585fa074c2b681a503420d94064827b014a42acab781350593321c630927f17c104d60f882c909322f945d98c8317021d1409a42c997ba317493f8c78804311bc0fa8087047640543c78127025213dc11894210b1216042c7861900ae019c012865305924784010835303a63e741b4824d1ae10d4e76b91550c6a09341a281a101910b26237858f0ca607d4043823b202a05ac09381290f1e13dc11894210b12186402b8287059239ec1a9809b1216074c8b783490ca60fc428a867f2a550d4e329812900ae019c0128a1b034245bc0e942c98ca607d480a878f001e049c09484f700ae02648d3840d034a074c808864502c60b2475784192ab20d4a206c1f521fa1034683446f8c32015c653446d80ce06845ad828e888312a4ac44435869245dca0f42b39b1218da0e4c2b3225505b614a816c82730c5c0e4408b8272022a1d3c5371b750aee10582ba860f09dc76e40a39a9a028a008c011060d04961b283a68063412c018409d813a049208ec0e50239014e3018052884b152c9a841cb8396315a20fc2fb14c10cfe8bb817b0c6a0cfa204c89906a1101e3a3872a85d3247c174830288030afc1658e84857b3a6477082bd0ed50fc621a93e0803738ec00d8e4c87c743c49ed43db8bba258caa580a909a243f21d8c7371efd0e9e23e8295023a42721b9d2c514cd0dc633295370e9e433c460864d0bc20d4219ec33d06e20dcc437437185160e9c04394b506e239641d7d0a30a2e07d4a10869e874f45f4a19437388aa2ff219ed4eb067a5604330869b007653ea19ed4eb067a1a6c84f83ed02d20f841ed8dc0829b16d49f0814d07510cf68f494970d35057e5df815e860f007c04c88ec853b02fc97290d7049f1df438190bc826b1aa409a4181a4d22a5c1838a1c82af0b2c74b41198a720f8a084c2171f1502de991926914320c1c5494089945a42ec1d8404da9a21a2c4a24029a6f6370200dc2bf1c710016014801b00663f2c0848e4d0212093c00d803302320134722861f1f92001405b83a71c81013608c8fc90212093c219801b0112013401980290cea04349a2940b07c2113406981571c82392c1fc88611c8e3fcc361882282af113422793ce8233006c7008109849e10cc00d8089006600140158e251c4204241f0844d01a6468470c8e231fc21ff43fd8769100e11c470d81571c3a0fe408c41578c3e120423741199c46389470f943f085215c2084c01b049e502c0194089a40a00ca026c01b0066093c225940a806700cc70b802b1c7d006e00d844b01ea08e4127802908120224026829c803708e40ab80f502123db41f8905716b60fb41278107021a006c00f8025023200a4159803b030211042098ea912a1060601481810f220cf444687b6821308e412781570212013432843539e1e0b2477a433d92e63c2208cc239049e00a407a8157021a042c00d8119011211342e7832b80762d6a0abc0f5049e))))) (q (q (q (ReplayFast.packedGroup 6 0x43ec29a832882db062c5be808502362f843a1814b168e0c141c287df0f5a1f843e587dd0cbe452c816821705362f843a1836b08fa322c0b6826718fe089470542678d460ae42ed8c612722089612185bd04cd062e0c18a788237046c0c58225054e02149aa836106ce0dec521828704f207fc24d81b711162eaa153c11b010a1d4c18e82871226500c0ff8baf1116322a112c1bb0ea60c743dd411ba4ca046c0938753183a112c10381111e6e319c2688c85102a08945da411b823602140c5811106f6290c0f480af0c0e049a08dc753023626c4112c31d1225046e08d8084835b222c0ff418b80ae259c0c1949b069202140c58bb5175e26c485484d90221062e4b38287010a07fc122888b03fe02144f18c8b088e01840ef411b9116049a042cc19010a046c53d8057190e08940d6808513be046c53d8057190e07c40c584d10e6e140c42787e72779046e08d8be3054e321c9328c8f010a277c088910b01820f02153c2a709fe052c989827926710a9e5f18b4902220c14042879f044b089464741b5801e06d20c5c18b035b046c5f1418b810a277c02b8c8703e2003c0fa87450222062c64084d30a06213c3f381ad0706323a0d6c08513be39cca268bb08317044402b8c87001e07d40be81ad054e062c64742a7869209220c5c18b20f6321a0c5c085031504be26c8fc0823702144ef8111015e0a1c0ff80bf0236323c0978a7b00ae321c0f881c6825f0444143808513be07fc05781e921e60444143811b191e02144ef80af03fe02fc0f481c7190e0a9c3ac80690f021dfc3e587ad04d6090c1228bb1122612d4187831d05362dfc0978c8c854f0d745a441c78e6e13647df411b810a499408d86dd262502161488c1902d602140338a7b17c62d2418282bd06ae321c41c82ad0fc2323c3e582bf0e8e00ec0e3813905ae2ec45bf82a7270231e215fc06714f60af4643849f19190af622b8c18854f03a453d858f21ea513c64382a717c50ab63cf8110854f323c5a48ffb022109e62c7831d1bed089627f818b26264ce460c803b0b1e14920c5c95f001e062c11c8075010e2dc405081bb27d9062e00788c5295a323424c8c7882a7003ca5a40d38c2a034a0a4c00f2571034e069814881cb03942e74149831611940a4854702d6062c144829100ce102c2e78dcf26c21b840898689064608940a9423f8aa644f20c5c007031608fc2e7874b0dda4e5211fc149031709e40c585cf20b2117c11f949484f3034c863423fa4ca0a44149846481a7034c0c541c5801e0e820ddc15906fd05fe3a388e32aad056601d86190c2a05648d0886282b300ec30a861902b2067c9308cde82b31854305926505160a4c95884d100761d1c0e380490c3205fc892869b2342071417b84fb0c8e399a088c159188a2ff40888bcb047e06ec93281eb189201a41ad93db0bb6112c619423f82222f2c0ac8c45047e2ff449c89371276310c4648ff909a21f8c43682790cea163c07488550cca397414b8c4926ce4aac9ac85370bae1764056863d16650a5e867803b287d09e64378c3f010e08a2088c159188a044413c829710dd09e6088815924ca01a42e78279050e31ca13ccc4906c22ccc329945706ba3dda088c159063a1d4c14394030221056611f829317fa0a9c530845504f201240ac42a797fa021c22a800f295a0e7c61f4279851607fc5e5861917fa24e422a844d188623246198ff909a21f943ee80c910324064437885522064f0c1b883f5174218043db423f847e2f2c13c8293188909e611f8bcb04f20a5e143940503fe019c4e585f500d231cc1ed8057188509e611f8bcb04f2311c14b8b6f083e2cca14bcbfd0b1e2d8213cca6106122cca11fc37b047e29841828b32847f2ff404380e9001e07d496b830080fb003c883407780ee01f41894229801e52b20efc00f1189014e30c854303be014c30c858f1bc61b841bb42218fa619a20f1c00f02d106ee02b8a608373003ca55418b82d60f3a0c3c6b30d6e21c20b6d335168d05ae0b6808505ae039414a8b2e82cf30bc1858bc282b3209462341438d362d2a09ac7470076422a096c38b053104a63b584010579049e14381fe8223244c63941039c620b2c72640eda08e07e40be911700b606b2074c00f073d03460078296819f3ce47aa40cd80ae2f82064c00f03c503161c98f2a80b703cc02d9480814b5384191409f883a100a027c067004a059a010c11d0ca5006e00d8515057e1382007c1270252019c0a58021001e0c840b081590636013c04f81a31d52034405280c523b63fa46da8033030e30ac11682990c2617d47aa40c5809e029404f81a31ca502960938129001e056404f8ea901a207d446c83d50149027e027800f063605641908127025207d4033858d1cee3e7c0d78179018a033414580c9013e194c2bd8e5302c608fc73a94570a32428c6fa40c9989a173c37c8284818b07d40278067001e05642c681af02fa05e473b831b00ae031407694d3079e3c1c19640c5809e07d4033800f02b216341c48e52814b013c007815902c20c54093812903ea08fc3c4852702f651841a1409f809e003c0ac8321024e04a437e85f7023608b4895823f11d9013e00781b900ce00940c581f5009e01b4807809f0252049c0ac8d1d045a4e9c0d081a50636058418a83210042015c0a592b107c20f3c01993c1111a) (ReplayFast.packedGroup 6 0x15fcab58e570cca0766a20808283ab05ac046417380ca03ccabf41678b7e0e720aec01719f504c60f680e3852a0214aa68728815b019c0f9890903aa281a046c0170555019607a806502d602b404682d71de201940b594eb015a023407a82d71ec61a6c227801700ce0a5414882890262547c0ec80e315b6057406187410f62085caac4131802e019c14a89af277227fc7b4890906ae284a046c08d002e019c14a8afa811b02b403294eb011a1a6a084d43d1936192207bcad30c5e4a1c24d8c34815b03dc07580f3213e02b412e81e502fa05dc032806700760f8400b951912c902b64b580f30522427c2a58065089e005c05684eb27ee106c2768368815b03cc84f81b1259a03ac14888fe80cb019407a949705ad0196a75801700ce525c00e40178522115c14480171582114c5fd85df00ca0a54932924a80cb0a546028bb900ce29840f5890f27ad005e03280ad2252005cac740ad8512019c22b817313ee114c52880c3015a0a541488a3d271e296c03280f502ce0fd4a0d81090261059e0b380f325f505ce0b3806501e603d426280f508a603cc032830d04cd059e05680650512115c148845301ea0a54a758241042e05cc10281670b7e502c6b54205852a4de4778417380ce0a5451e8a5114b627dc9c7878a815b02b403284570522019c51080e19e2e199c077919a815b0194079845301c202b2089c30d27c1038603294eb02e61a6a056cfa7061a020a032c4530522115c1448065015a0bdc07040ad85ee019c14a8a6117fe24844928ac117f62ee460281eb0a5212742ee80c327ae1f843f28c0716c614d43e58819062e10e486e8b67164616542a8914b054202b2032c06508ae03d416b829108a6019c191902f0226194a032c0f505ae0a24102845708a60a543a88689285a08441a8938b1c6612ec032872084230b5c14a8751040a50b4344823b24c2084425c943b0e41084616b90a5124d03861028067052a30640708728803312f425f840f0fae53fc0f28019003e1022070ca5318162eec0f5852901c21f9460e881911ea441460a417388ae525a0a0c00f04a1046e148811a827f18641e941359636230c4848aa4823f38241668e2481df150c0778619042204fc0e0811f0caa44ac3158ba680a705cc0a080ef08ae462c11d854301de18640798053027e070408f8141026a084c8084215866e38ea0b9c17301de186402985432466156ca7e813f023e0504456939b12da4b0a0b9c0ef02824b9a09fc0ef0c320acc11d80ef0462084483481730282282409f827b089e087c0b9861901de05042b6821514c24df49f9849f0b85085611d8141027e09ec07983eb00a6087c077834902e6395426890b1277104fe13d80f30476150c07786190462084483483eb00a6087c0b98141047a047c31c856d15b604fc72a828d0de247ac7b28214827f2b6c368937d18a604fc5b9427b828203bc10f886f043e05040b980ef04f64ee2146c23b034a06841e4427b8c32087c07781412626087c0a0817312fe0d242b690bb0fc621b42df85fa8423084410fc0ef13f905ce143821f04f61d640b9427b84220a4430c821f004a03bc08f85430269089632785270c5218b4976421f8476500a108c0ef0282462a0c5c1550c8905ce30c80ef0a86193c31b844b1c6503be30c80ef0316163c08d817281df062c11d857f0d1a1a1c077827b0532244c108418b8afe08940c5823d00a608ec10f816f0342099e2da815527c108962c786870d1a08ec02880ee843f062c2bf823d0b1e014c11d80f300a2340c0a641d589b229820c5c58f0282294a0b9c2991602117a0b7c0f31ca505b60798fa6828b0354ab741418476003c318413f8cba1a144428d5a826b47ac36341318bb6404c86040db876a3a2a048d10d094d019647a92c280072d1c0018baf012231fc03281bb0076021408d8be113ba07bc1a590bb0fba1f447f3813916f902460328747007606ec0018baf13ba046c5f081ef010a04d427386af06921bd485d81390b1e2d1c06987e116fa51743e582f9270231da032c11b17c227740018baf191615a43ef88650fba1f443f28785069e07bc0428b47012207d400780db02622df4032816f0356134436781108263423409d83190536029c8c980612345036e5a38003175e046c4ee8be10152036c54e8b7c81b7003c2b487dd0fa21f943c281ef00ca46bc0df8c7701b60184a564091968e000c08d834f175e29e404881310342016c6f9810b020e23eca5c8b7c8263046c4ee800319160d3c04281110b7602bc1b485cf1cc102465a3811b17c227740018baf19160d3c04283690ad21f7c43287dd0fa21a947448e63058a464c0df910b0221000e08d8299168e046c5f083570282021408d8be10e8627740c5814b168e0c141c287e510321f740f7836b12b2256c33a8145026204fc1648c610bb61d6c4a6940d0182447487d8439077e14d4048802b0006494442c8ff50eba05cc201413f8282305c06a85f122ea09342c7821f062e04fc14641458316305c63b93e904490506042811b17c21d0c4ee818b02962d1c18283850fbe1eb460b816d18ee05141218357044a05043a381111eca02bc1354145982e05b463b818b02362f845a383050296349c112949902820f2c0ea81450a5e3712112c08502362f843a189dd02960e143f288190cea0b24630894d223a)) (q (ReplayFast.packedGroup 6 0x34482f4147a04e42c44e193a5185904c614a897f166204c44d98bc1178e2ee405f8135815e071a098c29506fa04d43f28785026104d63a2829517fa1e7c16989c68263270ca1c8c02823305642288293052a3e32089c28b022605645664113852a0a2c4c78293156a07bc8a3835b0fca1e1456080af0492448c56484511585043e042835b052a0a2c0878bfd0492270c9d28ac8821f021435f837b052a11447c6410d81de513a084c2f704a2050483a410188fa0d9408e86fc81ff005c23240f381de0902050ca2714862d7417d8b1480f31d44832402b80560f44780402b8056525c015940b29d601e2015d17d1c2a0fac77f8535014238f401583e11dee2c4477180ff10be04040798efa820308b477f917d1c2a3abca9f82a31e06427c74440f3814238f407983f91df2108408840ff81e645f41f583e11dee028471e8eff1c2a1ffc3df91cd0faa11fc77d83f91df20b44210844081e7028471e8efd08520442050c3eb1dfe14d400b83e11dee028477e8111083a0de477c40a1a3de549c77f917d1c2a068c744802d037901e67818eff22fa3854744846b11ce08b4757404d8c0231f47a79148806308e400f4027807a009a00fc01f010e01d200fc293003e03fc075861900621d3c22688b300920fb40268dc08063007c07f844d006203ac14a806114c24df41458079093e1d144e78adf0b0901e662980a1139900c607593b9006201e45a5403181fe03ac14a897f0bea356c3f28785006201e607f83ed089a185414a8357009a2c1c6fd81a72761013630a932f020100c6030955329da127c461401f81d60a54128829312fe0a2c117801f10ce26245048bf113e202bc83480bf038e042200fc619052608bc14580ff00fe0fb42268615009252ec0268079003e04ac018407980fe0a540128079223218548ae83d9006204340838ea91b9900c601880f3061a4bea07ac32f021d004e009865281434ebc369407581ea03fc03a811316e203ac14a802501424fba089c00f01fd040630a93e081ff03ac973861901d6417a07ac61922fa0a4c07a800f052a03d402481bb03060da41d040f581d6012414994bb1236076430a80eb00920a2c14994bb123640c42d794411f4d03ae8be80eb08aa0a4c03d94bb00ae2882079cec31c5604644bb40eb88aa1144149829500c20a2c1108615052a03ac7d389bb17f62ee456093e11082090c19a40eb8c2a044a073c68f0ca5038e00b80cb00f60a62065c26f019634dc02b8b2c8197032c0ff40d9801e1fda065c4ff16be0bdca3993ee80f7032c03d80d905162b1c56540d980f6038c1458ac880f7039c071873d16be036409d80cb0bea24cc17b80eb03de03cc030807500f6292c3c187e3145a0d240078a7112ad03ce17b80d91f562d7a075cbc5177a12645e040e781c6032c14a8b4e81c7015c06cc0cb01b2032c61282951ea607bc4cd8b5f051629d416a82f708a227e42ef80bf0c32185414a85f5015e43cc3be90191026220c13990dd042e012c2ab821d04863f1c42c8241044225a49148e2a81b32f1451e849d1779032e06580d908a24b9a06ccb5f05ee1e82065c2f716be41a40a3800f1961031e1ad8248816b003c9a740b389b22e241d840ad8a46089c32c408d817e03045614067aada2f7a032cfbd22ad017602e908e80a70c84032858f00a5019602981010d35014e029869b2ace152c1dc816880a715141db816907de0b7a011d539004500761a490990af5005e0658111002e02b400e806501ea03cc16b8052802f02b401d815d002e0362029ce5501064aec0b640178196023422780b5002e014c03385bf281e54041448adc80cf014c065808d089e02d4148801700ce0a542df8357018e02ca029c01d019602d4447817309a2023422780ad0522019407a806703ee40740798053035e39546e986e501fe0c8a065c0ad00ce094205ac0b5002e0a445f040b5816a019c52140b585222c540f680d9016a134408885bf01c502d600e80ad019600ec07581f7016a0a44a1f86af01ce126c3b38bdc81cf00ec93b87471b49036614a808481970a4400b8067277102d61488067016a0c8c50f81ed0522007403282952666127c2278bf517a62f642df85db1eae429c0798e50816b02b4148801701ea019c3a3803b05ae2d6c2bc8232815b02b408840b387fa2c6a056c295015a032c148801700ce031c0598b2116aa0a245538f51121102ce056829501960a24148801700ce031c14a80d901662c6c58e8a9909b2177441d40b386b6092409a40ad8166007403280ad01e605b404183a30b5d02b600b8067052a02d4073830506ae159c5488a9521620a2405640e785222f9a05ac0b5060a0a4400b8be1016a170426c8130816b019c521835d002e019c1248a78816705ac14a8291008a007400b8f931e52019c148816b002e366405980b506d20a4400b80671b32005c27586bb03ee007403280f501d63a740a382d709ae0a242d792fa816b02cc00b87cf03ee007407a8067032a05bc07581e5028e0b5c9468289087502ce07381a7016a02cc66481c10ba505ae0b58f5105ee0a543949501010905ae14a806880a31b2c1ac8aa2803b05ac069801700ce01440ea88b50039075602880f301a607541488d6502d6005c033829507ba43d40ec405183aa44a43a380d30a8203bc0b5805101e60a446b2801700ce) (q (ReplayFast.packedGroup 6 0x5e1118016824b1854092423584460d9c3a69008844749940034029805203fa078c02f01e1058630c834a8117022c196415b82c2056a102c2352315080e30d8222831f23bc0034137826e001a0bacb010675057ea178006826f034ca1440e5a76e0942003c6150b9e039430a80d301fe19e40038b5b051e1ba4a01861501fe474c18885830f66056414c820301aa45d41e5866a8203301c05781bc81cf3c3c1658e8a81b700ac77a404d8b5e0132067c2970545031630a85f50b6a38ac0678976817313ac05c900680a3533c06d4043823a11f2008c05101a6069c00b92650202031413a822d070e016c0ac804305e64eac00882e3252a0f2c05c88d7022202140e985bf205502e601d912a80a30404062823b04720e1c0c781a700b6066c05480d3026e0fcc1de80e70a9a0444034805102b20f344fa82bd02123ca2028c0570896465c8c78731010a0d2406982f706d20cdc191902b066202e40288ff1235a2f5a028c1fd040a0144108412382460afa073c1a701ce465c32940e7818a09d41c3815900860bcc45180e6826f031413a822d070e069c01f82e7270a00441798715231e0562080c0c5070e069c069815d05e629ac080843d25fe0442080c0c504ea05741c382f3048603fc02b9265045a069c02d83490152034c17b93ab065e02149259197014a040431c813704d61ebc3d688910fc621a49ab927b178d04de5a58a0d093a2ca2080d02b164d0316062818f034e066ca9a8a33020217ac38d81a72a7a29ac024861b002a08b411d838700b60d240698095089a4ad41b482570d761ad42a592c3022204dc0ba85c120550406535860b0c360054519815f06a1005e00b81008043005c0104297802e3562001c0170005009601282968443005c11041bb802e06ea0c3c025030d04b600b812c84eb005c13a4029802e00a21a5c01706dd080e00b82028677005c8f0411d802e047219bc0171e490cd600b9540865b00943934043802e010a18cc02519f90c5e00b836c862b005c2314313802e282a188c02517310c2e00b86dc8607005c1b94301802e0e1217ec0170c810bce00b949485df005c4bf42df804a0bba16ec0171b1d0a3e00b828e85af005c6bc42d3802e2e32168c025274d0b3e00b89da859b009475242c9804a365a162c0170fa50afe00b89d8857b009448e42b3804a15f2156c01713d10aae00b897c854f00947c24299802e0a62151c01713090a8600b89a0852b005c4ce4291802e26a2146c0250a610a2600b898a84f7005c4cc4265802e264212ec0171319091600b89d68467005c4e84227802e275210fc0171305087600b89ec8427005c4d54211802e278a102c01713c107f600b89b483ef005c4e441ed802e27320f5c017139d076600b89a683ab005c4d641c1802e27920dec0171389067600b89dc8313005c4ca4183802e25e20b9c017132d05b600b89ee82d7005c4db415d802e117a0acc01708c1009600b8024827b0d847d18912826316fc088410fa98e3242086c10d09bd019e8c5939b002e019c22589d92982043c091d31b010a1d6c9598a6c821f462c823904d040d042648c959681cb185407240fb8b76044204bc07b010902361ca903b25d5019e8c584552735005600a808d0c2a1d240d3809700621864024900924ca0f4c8f78b2507762a6c8df4015811a068c14a87d30c2a1d2414581a7012e113403380310c320124932819d295a0f4c8f78ddd002a074a04bc031011a012493281a30312024693292e6811b185404690eb0d5e024480386b10dfa1d242fb8717052a009430c828b166a04740848239045a016c07d854b012e155207dc6190c2a17d49e08db71c1e065c97f8b431d2a4be437f812301f63d0a084c615011a024487586b105162cd400f81092639023614a8619009202340d0923b003e043c19e803f06f205a41288fcb0e92185484292771de60c0c18881291695043e0468619003e49940878113889a01ea087c3d32561023604680c580f608e409f408da3de186402486150e920a2c14a80250bea218c84286ab0d5a1abc35888a3200e068411692650336063c1b9808d2a6a02540fe8533258604440ff81d31db2268c8159343072e48a42a8820d0b2e091442c8799176618ec062408d852a186430a80250e9215340fe809500f70a2c03d81310bea043a03dc08d022604c41bd807b052a05644e289c3093e223c4c08b4f09a2003c0fa813d019252b438f87f882b307fc14a811302620dec03d8159069205ac3f287851082018497280af1ede003c0c4415982620dec30a8159166204941ab87da82b30574089813106f601ec30c86150bea3bfc0b6931d0472016c1168e0f1d12065c016815902df14d4780416d852a044c098837b00f605ac3ef87ad02ba02a4121826482d741c41be81ef1389057630a8e53022604c41bd807b02d609547a7816d16620574771416d8c2a44ac810415d8b5e04c41bd8b310c32185477f85f502b905ae2d7811302620dec03d86190c2a17d40928b311dfe3b8c0aec02b25f608e411680331dea543475741599eaa1e6c0a59532811b0a2c228811302620dec03d829524ca271c6188c09011a1cfc057805e828f07c40f48bc100ae28f2098c2931775044e1498bbb0232044c1498159028e0bdc1908130828f0a4c0ac8b31052a0a4c08c861902b20124089814709a2) (ReplayFast.packedGroup 6 0x9430c833100ea012c00081130516007c30a80af067a0bdc03d8059036a29840a7802b06b60d5c1318e971e2a427c2a88f3902c615cc33d957710b90166121804b000207bc089828b003e17d41a48bdb06fa080c3ee90190c5e223c26880c914c2127c07b849b0aee199442c8c3b15ae3fcc02c407b83de19141a4837d0fca1e147ca8841159d01d608992b0809b02a400a804901ae4e2402f402580f601d4012804b02260a2c22a809507c2029c2d780c31cb2033417b82430102223c268804d0d81033630a92fa81870d7c02e81d10405029e04a807507c200cc089828b003e18542fa8e530b6a3b0c47c8515014e0bdc72c835f2422423c02e820314920ccc94e40a78c2a394c1a486192782012c00081ef003e17d49f0837d045a1f9406689770f0a02bc972931480eb0f9c03a4025804a0f8403d402580f60a2c08980a701860d7c72c82f7002a00cc1de80010096185422a80cd0486039444784d1221a049401240e5a75e2b540fe8c38804b0a2c0898ecf04aa185c19a835f1cb223dc149861503723a740128322819b007c30a85f51d8654344bb40c3802a1afc145860b003e1854253859b04aa394c76182a904121452053c01502260a2c30586150bea025c1f080a70406129c2cd8dd31c05029e2fa86190516044c000809707c21154025835f11ee396417b8125037202bc08c809f00be035c3a28bb7053e2bca04fc0c1017e2b7c9d7849f13f50006188819d0096044c14580011086213c80c87e7070645ac7fc834905ee00c472c8217013e091483f827a813f00540724001814e012c0f987450a06134427f8113256200040fb821f076201dc00a8244800313fc08992b10062029c025828b003e18542fa80cd093215dc42f87770002030c04f8383022a45aa061c18301d205ca04fc7dd20321f9440c85f5003e012c24c857710b23fd40f987450a060dac30a85df018643748819287090a120c2348247013e388a066c4ff02264ac401880a7009607cc3a2850309a20dac145860b0c36007c30c86150bea045c2ef80cd10023fcc3bc8859000215dc33b86831ff2384c3f287dd045a206480c82b921ba440c94386a1095a48a41fa8243218a16c429982d705920702066c28b014e00c408b804b003e033402c86831ff1045e0c182290311033601880a7009607cc3a2850309a20a2c00f86150bea15dc066885f00b21ddc1c1916b0002045608a83490c89029e02581f30e8a140c26881130516007c30a85f5093e126c2bb88591fe600c405380cd00b20e0c8b58ff9022a0d240c540cd84ca05cc0c483b1004a09ea053c1f7044e08cc1d88025048901663f287dd1032406486e8f0520fd012e025811305262f5a025c2930516012c02c8311157501661458293009609740608111015e03343c188490efa204c089861509fe07c40e392b1157e005402c86c9086e13441fa841d05c6223202cc6190c2a0a2c149825d015e07c406081c7157e00544b4801f0bea48a442c885f1f8e1ddc92e81170b5e016475a83f725e22ae202cc01505160a4c00f822d00b2023c0ad868315790166116822f051616bc00a829304ba02bc089861b0c2a072c5ed820300b207340cf80a71ace05fc4f8411792ee08bc11685b527c233bc0a083a8809703343be8813203204442ef80c3278609cc83f910521ba440c12183f502da044c10b831125620a4c0888619015e045c0f881c7009600545cb8bef0062090400887f28097185497d804b003e154c2fa86190c2a25a491488591fe60f1c1f685b505da126c7aa8f970292391208bc04b003e154c305861b0526186430a85f5172a2fb430087f321b6382c0d3811712d248a442c8ff3078e11fc5ce40cd852604442fa81ed02d602bc89181e9012e11540668a4683fb177c0fe90dc82d70a4c188816a83fb435413941ed8222232c0b6c29303f9045600a804902d9039617b814101c9016616e805904a611da07ec22502c5020662a81ed022a18ba03ac23900e9007e07e808100f6007c04a83ed05cd03f60408619003e08e41e9807a8103044403d844d0c3203f200fc5f5012e007c30c8081089a03f619d80fd061a0982040c01f012a0202130c6190c2a38aa00fc01f066e186419d82611c910cee30c86151e59098614583371cb20cf430a861900f611342fa82611d9a119c5ed820306be0cc219bc07b067a04fa198c3f3012d02062fa80970c32007c30a83f305ea0202173c61900223bfc1f9861505ea0204008829305ce05e45358049002a11545c8833f068a1fcc38d92c3187d0cb633d87c48623115403d415d86223b92075c15d01d64ac2188d17d1c250b8e1f08e7085bf01ec0ae41e5a5523a8ca5781e4855f00ec34d428d851a0abc16f42bf801e00440b44077801e0344483807700f902d627380b4856739247268e311c02239c71a40ff80f603fa140c0af1b81046608c803b0d36056c00880d3037608e44fa8193a5f6044208cc03b0d364494069908502b604640c9819f04720a041f94119a56204640ae417f80761d1c37a82b3080d056e01d815b01a62a6c471912482b700ec0c7817e82370a4c08d408b96e2022a03bc15b00ed0af629f9330825f1cdc0974025804a06ea01bc00f006d042608487b6852f003c1a3428f844644220a3c1ef028d05162f8814481db13940764275801e346212bc2232011)))) (q (q (ReplayFast.packedGroup 6 0x1d048878a35001a1a0c7fc894f162900365a38023001a0a8203bc01725e100363a081f12142552c51a80af1f82211c4218845109e443c38587070bb617642eb954f0fa220d43d6880f037e070c05d80bd001210bc21883990a72025403d84b3080a450c40687bf00ee1e541528171001a189203dc07b080a3fd411b4095841a09a203dc39b046d003629c839900f601dc134820d064e003404a840510123fd442b87eb057a2394082409589660e6c43b82bc80f7203443f8405057a12ca03bc7ab00e3092c1344023968e1d042de82a103e201c403b90a12152552c51a8023108a443c1aa85d70a6e1eb4407894f015e04bc09a843101760024134824b23861ea203bc6bf2b0901c65a386bf162a0d6c124807080cf019c03d8b4700ee0e1ca01807506920d8404a86a506820162033c077070e028c03394030521019e0518b470e82019c03b838728060a1c55385dd017e236c59d40a380ee0d8405181ad1615028e143807680cf01dc1c38b4703e201eca0183610522019c143828880ef2d1c58a8349014608e485880771696028c11d84d1000e007cac2407789a219d40528fbb057e01da052c67503c208a44aa40a381462d2c7dd80d902a60f12051c0a3014a02141a48b47162a45ac3f1886d0fbe21945a687c50c722b9434d40a5814a2c541288369014e163c513809f027e199cab2832f2a2a4c02053c09f144251cc93740a59a8e03a40dd40a3865606ea039c0351c25019e4458294809309fc05340478f2e011c69a404584b2394a000c001022100e620b8eba80170fb4039815f204600d40228f0b1d2a3cbc01c88e508b23f6c0a893cd07ce1fac00580f90a2218747908f131fe64832022c3ed02be1a6c01a804501ce0b1c0128111084e108c1ba81a702050116039814280733a541658f2e806b01840ae80391d0e00d40af8ef10a7a0eb43f587ed1fe63f74043822f047a3ab477785531cd619d403983e71dce3c1423f8066807301840ae8087008a01243f58ff307ce3b9c01c822f1d590126975950b1c76108c0d18eec807300e417691bd1dd501160af8ef0802f499400b8049008a0bd440b802d02ea27d2022c049013e005c051804503ae05dc0bc817d22ba2bd408b828520f205b2022c049013e005c11180b50e461c5438e8045087e169c2f786f5063204740b9825102fe23840418415014a0a3a0bfd2cd11fa020a0b9c00f1abd02d60518049002e206c9328173010e03a411480b5001e07d496b81ab0de200b437594ff03a604543b1812882e7012404f801724ca05b49c8802c82db094411680828147012400b9265044605b401681151bcd0126051804902fd028e1b382350e9a07e41118a9b1bba05cc0518e9f035209d4470417f84460d9c88685f7046a1d340fc93f5014606ba00bd2bb002e39d20b9c22306ce1d3411a8a9b1cb505b617b81c504a105ae24f8c8a82c704c4042415984de027a055c0ab0176017a0abc4ff01fd048e2158011296500060008122810b000404240038002000a034c00100d104b6000812c8053000401440898002022205bc001016d05060008590827f000418b412580020c4a08cc0010615045e00082fc822b0004179411380020b4a07bc00103cd039600082ce81af00044a140cd8002492a064c0011455031600093128187000499c40b9800226ba054c0012649029e00085f2813f000414c409580022c32047c001170d02060008b8280f700040ec407580022d5202cc0011671014e0008c58809b0004650404b80023292024c6e30de2095c02486f10dda02e40908e52809300ec89586f10dda138c09090071ca50116000843f0fae138c0ac4031800204440428c67008a1d6c108402d80020562012c1571e61007e01d83d6802b014c826400186220164012804b000207bc089828b003e18542fa803100c20054024822d005a394c4bb891506920df43f28785009a19d4190857710b23fcc7e38f050f2e11fc14092e4809b185430c828b0226012c000807500b200c40308015009208b401681ef1ca60d241be87e50f0a01340a5800f00ee3e5c82680c4809b07bc04f80df015e21ba016c28b0226012c00080590062018400a8049045a17d401286190662007c30a801100b6065c100814f005a3d548f78f38809318549f0931d015201240d382bf013e3bb4026850100bd00562fa80250c3200c4030833100b2000402581130516182c30d801f0c2a0bdc3418155067a02bc00a891512d22c4419482e11f2e11fc7608e44802b00540248adf2216078c54b403180b20094000804b02260a2c00f86190c2a17d403d82f70d0600c41988e0f0b6a0cf41a480a9002a012456f90d722161d14651407b80b218540188e0f0b6a00447094059806201d402c8a6b027d016614585af0486012c00081ef0226007c30c86150bea01644b4807b06920a740408e3b06fa08b43f287df0f0a1eb406f80dd04d603049d79315159e223c20e8eb481030a2c03d82430096000402c8349053a17d401286190662044c00f82f70d06396419e8217010203049d78adf04920abc570407b8c32185402c89690bea090c000804b0516007c322807b05ee3b1c0aa8e5910be085c3bb8081017a00240354081848607bc06f877d203209c40ff407b8c3218544b480010096007c2fa808f045a38d498a80bf25ca093c02f40598bea) (ReplayFast.packedGroup 6 0xc7493280cd031e002475d8f2d003614cc1d993c08067063c0668ef10afe161c0048b3114423c04ab280d706d24a440ee8161051900960128ef08037027c13785530435002600492651a4a08b4004801b045e00ca01ed2650236194a00dc277013e411c1b083068013002400d803d04ee027c183832f00ba48440968445088635041758d0c807b002407f83e7000e00ce019806105ee099c01e401b800e00cc7298009000e00cc13b822d013e484411790110c8a3fb40244009800e00cc0168433045a08c4117801b00aa0024800822d013e00cca0188d3027a0d84489810b26aa1c54224909505a2146402080fd25f6515a00dc5b5122a020c715801b10c2019c28a405580120a0c04e8448806700cc1168059045e063c0f1822f013e09dc707931d0093055400b4033845e08b40d08169115e005a00dc0ef031e16d4715855110c220047f9877910b233bc1d4909f278200cc006857506124502004c0090b4e158c21f80488013006c117822d001203bc035812504fa0154a01838d00be1c6c23b86670ca5017e02f806b039e002400d822f01de08b4092838d0e2e0d84181827d00aa500c0ee82f1214a08aa035c05f003608bc116800901de23ac035809b1d620bd40d08e6d033601c409f80750e2216ac17a918f13ea03fa03ac4d700ea1b941b4407581de1c5c1a8808b231e2f341d54071803601ac73682c5050e0e34038871b05d611da038c01b071a08b4a01809b00123a7c1a881870ca501ae02f822f045a063c47580d104ce005a02fc01b045e08b40c788eb034e06940a6803d83c6005a00dc22f001203bc0c788eb1c1e394c04d8eb105ea00f49e0825e8013017c475818f00d608bc2da823100c20bdc09f85151c560024006801b0cb206cc293851b1d9201c448a869b14120b344744071890235da035c18f11d608c4715800900c20bdc28a8e53071a08bc14385b5001a006c08582e9015a169c02480f70866245443080679fde0e9a004c231045e063c4758e2b00c20bdc2da814d0d3605a40048fa480c308b49f0405f813628cc7588f8100c2017c01e801100ce04fc0068129056a24146a24067871a0034174812880bf026c758803d00bd018604d8eb1007a069c02fc22d00bd0166a01803725ba018201bc05b001a068496e9403006e042c3298f9c806f003c6f9402786c205ec013830f050e0e447b38a33123e4d9473d402782f6244c3888345013200dc1438de90a4e16bc389904726aa07e402c81a3004e431403691be80b30a1c0bd89130e220d146f4935500b2358402f40618ca6017e581800c80b349943a683630d62001c02186f6802f2984004c0850546005c05785bf00b221ac02f806114860c9404f826f0e7619d415180670fc621b42fe85d70011019e8a38181208900260f787e50fbe1e143d680dd01be002405d80bd00d61dcc7f5807080c3499453c405f90d6016439d85bf054602bc00b806124ca094446788d105de291c51b80ab15f241149eb887300be0d3400487dd0ade02f4035852d0fa21dcc0b8957c80c3005c02c886b1462018439d85bf054602bc05185bf1a4a21ac518801700b2018433a800d06d218fc4fe8f7680c30a8c5268a9103de01d202cc017054601641a4807b00c2019c0498a4715221d0ca0e81bb06ca00ec3ee8b4700ee04e451b87d1150e3f9c514409380c2499453f406194fa01640308349012602963a884fc80c3005c02c807b069216fc030407b850e0d9c1b0811b063d016600b807b050e4d540338059012b0d7400640598d7e281418f8a8f0bba01648208a8880f716fc15180af002e01ec04a873501470bbc1368a46812b0a8c05785bf0d7e3494006835d1cc21f04a598093948616fc15181ef21de29da03dc00d0546005c033815b152229340f7835700eb2354539844b1839019e54b9265151d01861778a4706720f8a00bc2a3015e0a8c2df8963002e27dc15185bf12c6005c04f8061140e04645029403061e27cc32e800d04a222fc45e874100ee280426988931f82553c42380bb017a00243e581330a59018615184d920ce003200bc4ff005a16fc15181f100c2055c1e5900107ea005c0598a7e80c301840338a8514aa23342df82a3224207c43a080771502134c44981671f82553caa58843108a06fc05d80bd00121c1c2ec85d7106a203c41b84b3086214e403d4067818e0a1c52240618b7e0a8c0f8815700ce20a44158827101e1e0c436884301ba17ec8508893207201842b684d100ea27d41fa83a50859019e151806709a213642698075002e29fa03ac4ff000e051424c807525e206da03aca8b003e2a22033c5bf224207c43a090a102ce3f04aa7954b108a070c05d80bd00121c2c2ec85d70f5a203c04a8431085e14e403d83f50126121a02cc36101d90036042800d164e112c59e85db054203040888059162a046c5a580670e66236c0f4805714210166593800d0896003402b926500b2287403a8b4080b32cf405182a100b216f44a6405980b2028c39c82a1018243a2051c00d24ca028c1ad8b408147003402b926506b6287403acb3b001a499403a82a107f61d6c5a582f705fe03845824067801a49945a64023a0ae03bcaad400d810a04c4006802316990036033815b1f76019c00684d1052e2c9a006c00d0046019c0518b4b02b62cea051cb470542428442787e703e2)) (q (ReplayFast.packedGroup 6 0x7a4184878700e63ab400c8e3b1dca4374031863b057603c2007c0110016003c00e8021093e004a010c0052806013200ec005003a003c008800b001a004c17d80350092500c5ad804a800f001c5b0400f800a0084008800b0026052ca01800e80430014005800d024e01ac00e82fb000600dc00fc005006a063c0048ef11d5a006412085b70b72082c10c94eb20224f8471d8ee507160e3407a808d0c423b4a00ec005001601ac008801d280600246518b8f20d2326a00ec005001601ac008800704f22d841578b8509362e2a008c0050016002400686bf0022046c00b81410c7e006400dc3090025006601a80f31de5005e0029047040e063c006803d034a0092008c00b002a00440058009002e090400380c4802f001400b8009001a08f401a82fb003202e402a80a88033001413c8b610102126c0474011800a049c00585bd002607a40c78ef102aa425a005c0ff24ca3074002820709a2411c1a4801b0016004200ac14b002701ac002400f82d6005a005c097000a04dc44a85bd10d23bc4432867f230d001e33a8074800b001402b8007000200140a9805e800b004c0ac800d000a53ac077823d0462017c2c7800b003a384a005c18f016e00642de8014800b00340c7800f00be002c0048241006a02dc002801584a206045fc400f801a063c0ac869b055e5454011805f0016003c00f80c9002a00162de8004803f00d477180790869003e0ac813f2aca24b4079862d001e01fc153401d9dca3bcc756932b0fd63f1c92e83e51dcd006675d8e231e1a10647984015802a0c145b24015949a0be4517401381a6000611d8000802300cc0ff400f856e07fa005c001001e00d404f8087045e01fc00582af2a2a0da459b80b10141002e007807f045e021c00080351412002c12880650255002e0078087000200d4504822f013e002c128836900ca457459b824d0e461c74009936a801f000403b400380ce3a1a000c00100060e1c007831b02b60242007c00d0002000c1c38c1d019a00161ae8f008007017c000c23900020e1c001805b050e009c8ea806d00d5000e0008387036a0e3c0ca8003063a00840e4865308fa0112001c001070e06d4006838f032a0e44001800502162efc1878060800b00041c3838f036a0654143843b1ca5000e4698f8f05860c3c1584001801e08b4000805b001a0bdc008801507e64f0402880050cea056c00c863929de226c00e802d0796007c14d8002803f4f0497c82c10106507c7a6808a803b00440ad90a50cea016c27f81fb0896465c091819100ba007431689b9041d007623f801107fe0b0200cc01102b6016c02893c1001a02240348092802b0044006803f23de00ac9c290230586024ca2c811f28b6021408885bb164a0b6400a867502b6011c53f4015a3164994087400f845a000402d800d029607d4114804f219a0afc04f81df04de00bc00783f300f60054895865300864a5200ac1630125003e0b2813b23de0eeca3082c28007030c6cc81b70e860c041ac913e800300041f98003001e00b44fa92fb0051003e0078003000207ec3a8844b232e13f400c8192801f08b40018001000b0bdc19182d5000a08140164005a4ca112c01880388007000402b8229005a27d40ef92fb187d00061f0800f045a000400a802d0866001400180410292427c47090a30256468428c80f9020e00740cc81a503ca056c3c8401d803e4b4408484131c3e3ae47948e471e323acc105825a800700540078001000652c4037803b03ba4b349a283f900e1000e17b8003003a13444478d98803b000c08881b1003e0d246cc8793036d0056007800124ca465c225801500824a2c84f81a5031a468401583430af5005617b926503f6465c27287510032044400e82db0062388c78e80e5029e4a4a000c3232a3e462c191951f05ee112c000400f801e08b40da807d0692005415984d100ae0444057831481133bfc04480da81270b9479840398072388a045c05125fe08fc7068cb51d01022670a81db1d5d011e0a78e9105c23a32017c0db1c2a00bc023408381b63bfc70a8e8902de32d2023ceff1c2a011c757407b845a4c1a03cccbf03fd00c604280fb006101de004824080eb163c00d403b884a00ec4b5407182260fca036ce0f029e0802035c0170636054a033c14f00e500e678680391e5901863c694de80bf00cc04f405d80da0f7a02cc18f0a2a0ea416593e080ab0c3c8344033850e2eec02a80331839015602a8097003619d4065835b20e21f8c43687df10ca0cb42fd405580660332024c00901e500ce93280fe804f009c469401b812e03fc9328c1d003600cc08d875912262e7c143888b159500ce00d80ff0066012402a809f00124e4411e9265031e0884808912d01c60484086900123f6429403c40558066006c075404985be03fc1a48049006608f404f801b001217c406a93912b02549422480a50241012604f80ff24ca033404b8009037a2f140a38089129a1f7c60887ad00924e42019c01b01fe499460e809700aa15b402c8033037a24f45e24033a4ca351c019405981fe4994066818f1e0203fc9328b3080ab0024120801b81fe4994066818f0476006c11c8e228037006c02a838701fe499460e80cd031e02547804055837a03fc9328c1d019a025c5e2814706b602244a687df18221eb408a804984860404135401b81fe) (q (ReplayFast.packedGroup 3 0x340098003000e411c0d28206800f00140058009001a004c0018037093e049c0078007003e0752006c00b00360032004c0050016003c0c78009001a004408d9047040e509c0f5844b030a4bec01e81a5061a0162008c00b001e004401a8013029601245ad80ce8023002c00a800f001a0a8c17d8011000a003400782a305f6002c24d8007055609e41094007800a003c0049069000e0ab2008c005001e087400381d4801f00140c78009001a002c008800f24ca046c8238017284e06140a0801900a6006c10a4019800a003c932800b0896004400b85bf187a046c0a0873b0b7216dc0048185208e509c00681270026) (ReplayFast.packedGroup 0 0x18f00020214002800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32318 : (runProg 6 (evenMask 217) (s32318,get4 s32318 0) p32318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h42 h44 h78 h82 h84 h86 h88 h90 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z791 79),Z4961,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1894,(R (R Z5756 u36 36) u102 102),Z1894,Z1894⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6714 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z184 84),Z3854,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨(R u44 Z2191 44),(R (R Z5844 u42 42) u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3088 44),(R (R Z7037 u18 18) u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4486 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1401,(R Z5518 u90 90),Z1401,Z1401⟩,⟨(R u44 Z2466 44),Z6091,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3232 63),(R (R Z7246 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4741 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,(R (R Z5636 u42 42) u106 106),Z1629,Z1629⟩,⟨(R u84 Z2683 84),Z6292,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3394,Z7746,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z949 84),(R Z4981 u36 36),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1934,(R Z5775 u36 36),Z1934,Z1934⟩,⟨(R u49 Z2921 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3994 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1239,(R (R (R Z5424 u42 42) u90 90) u106 106),Z1239,Z1239⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z5870,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3124,Z7135,Z3124,Z3124⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4553 u36 36) u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1440 84),(R Z5541 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2530 113),Z6135,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z714 78),(R (R (R Z4819 u42 42) u90 90) u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5673 u42 42) u102 102) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6452,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5004,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2007 104),(R (R (R Z5797 u42 42) u102 102) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2986 u42 42),(R (R Z6908 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4066 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1294,(R (R Z5464 u36 36) u102 102),Z1294,Z1294⟩,⟨Z2338,Z5991,Z2338,Z2338⟩,⟨Z3182,(R (R Z7191 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),(R Z4606 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,(R Z5565 u90 90),Z1495,Z1495⟩,⟨(R u113 Z2568 113),(R (R Z6176 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3272 63),Z7567,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4863 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),(R Z5713 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u22 Z2773 22),Z6540,(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3557⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R u22 Z1086 22),(R (R (R Z5022 u42 42) u102 102) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5819 u42 42) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3045 127),Z6990,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4386 u90 90) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1370,Z5487,Z1370,Z1370⟩,⟨(R (R Z2373 u14 14) u42 42),Z6043,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3214,(R (R Z7226 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨Z605,(R (R Z4664 u42 42) u106 106),Z605,Z605⟩,⟨(R u78 Z1529 78),Z5605,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2632 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3319,Z7683,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4887 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1845 104),(R (R Z5734 u42 42) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2834 127),Z6619,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z4966 u90 90),Z811,Z811⟩,⟨Z1912,(R (R Z5760 u36 36) u102 102),Z1912,Z1912⟩,⟨(R u88 Z2892 88),(R (R Z6731 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5049,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,(R (R Z5848 u42 42) u106 106),Z2229,Z2229⟩,⟨Z3101,(R (R Z7042 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),Z4510,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,(R (R Z5522 u36 36) u90 90),Z1410,Z1410⟩,⟨(R Z2503 u108 108),(R (R Z6102 u18 18) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3239 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u78 Z702 78),Z4749,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1645,Z5648,Z1645,Z1645⟩,⟨(R u84 Z2689 84),Z6326,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3410,Z7768,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R u84 Z953 84),Z4987,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1944,(R Z5780 u36 36),Z1944,Z1944⟩,⟨(R u113 Z2943 113),Z6840,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,(R Z4010 u36 36),Z247,Z247⟩,⟨Z1259,Z5432,Z1259,Z1259⟩,⟨Z2295,Z5950,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7172,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R Z4561 u36 36) u42 42) u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1464,(R (R Z5545 u36 36) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2535 113),Z6147,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),(R (R Z7288 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 Z718 78),(R Z4825 u90 90),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5683,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),Z6479,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1027 22),Z5009,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2029,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2029,Z2029⟩,⟨(R Z2991 u42 42),(R (R Z6914 u18 18) u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4085 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1301,(R Z5469 u36 36),Z1301,Z1301⟩,⟨Z2343,Z6000,Z2343,Z2343⟩,⟨Z3198,(R (R Z7196 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z562,(R (R Z4624 u42 42) u106 106),Z562,Z562⟩,⟨Z1500,(R (R (R Z5569 u42 42) u90 90) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2573 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3292 127),Z7637,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4868 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R Z5717 u102 102),Z1791,Z1791⟩,⟨(R Z2800 u102 102),Z6559,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3827,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),(R Z5027 u102 102),(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z2102,Z5823,Z2102,Z2102⟩,⟨(R u127 Z3056 127),Z6997,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4418 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1382,(R (R Z5491 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u78 Z2390 78),Z6060,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3218,(R (R Z7230 u18 18) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R Z615 u108 108),Z4678,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5610 u36 36) u42 42) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2636 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,Z7693,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),Z4892,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1854,Z5739,Z1854,Z1854⟩,⟨(R u127 Z2846 127),Z6628,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4972 u42 42) u90 90) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5766 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2899 104),(R (R Z6751 u18 18) u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3877,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5053,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2237 u108 108),(R (R Z5852 u42 42) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3112,(R (R Z7047 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4526 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1426,(R (R Z5532 u36 36) u90 90),Z1426,Z1426⟩,⟨(R u49 Z2515 49),Z6118,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R (R Z7261 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4804 u102 102),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u88 Z1650 88),(R Z5654 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2694,Z6411,Z2694,Z2694⟩,⟨Z3420,Z7817,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4991,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1950 u40 40),(R Z5788 u36 36),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4024 u42 42) u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1282 u90 90),Z5446,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2317,(R (R Z5962 u18 18) u82 82),Z2317,Z2317⟩,⟨(R u127 Z3154 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4574 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R (R Z5550 u36 36) u90 90),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z6159,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R (R Z7292 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u78 Z722 78),(R (R Z4842 u42 42) u106 106),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1754,(R (R Z5690 u42 42) u106 106),Z1754,Z1754⟩,⟨Z2750,Z6503,Z2750,Z2750⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1069,(R Z5013 u36 36),Z1069,Z1069⟩,⟨(R u104 Z2064 104),(R Z5811 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z3013 u90 90),Z6970,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4107,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1311,(R (R (R Z5474 u42 42) u102 102) u106 106),Z1311,Z1311⟩,⟨Z2348,Z6019,Z2348,Z2348⟩,⟨Z3202,(R (R Z7201 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4649 u42 42) u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u22 Z1505 22),(R Z5578 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2597 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3296 127),Z7642,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4877,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R Z5722 u102 102),Z1799,Z1799⟩,⟨(R (R Z2804 u86 86) u102 102),Z6571,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3589⟩⟩,⟨⟨⟨Z172,Z3831,Z172,Z172⟩,⟨(R Z1150 u24 24),Z5034,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2108 u42 42),Z5833,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),Z7007,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4446,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6067,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,(R (R Z7236 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z630 15),Z4718,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5619 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R (R Z6224 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3328,Z7728,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z767 15),(R Z4952 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1863 104),Z5748,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2852 127),Z6667,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R Z4976 u90 90),Z935,Z935⟩,⟨Z1930,(R (R (R Z5771 u36 36) u42 42) u106 106),Z1930,Z1930⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6755 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5420 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2248 44),Z5860,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3120 u108 108),(R (R Z7052 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z455,Z4538,Z455,Z455⟩,⟨Z1430,(R Z5537 u90 90),Z1430,Z1430⟩,⟨(R u113 Z2526 113),Z6128,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z710 78),Z4812,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5663 u36 36) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),Z6438,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5000,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5792 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,(R (R Z6904 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z300,Z4042,Z300,Z300⟩,⟨Z1287,Z5459,Z1287,Z1287⟩,⟨Z2327,Z5970,Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4594 u42 42) u102 102) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1490,(R (R Z5556 u90 90) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z7423,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4857,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u106 106),(R (R Z5708 u36 36) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u22 Z2766 22),Z6527,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R Z5017 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2075 104),(R Z5815 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6978,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z353,(R (R Z4344 u42 42) u106 106),Z353,Z353⟩,⟨Z1361,(R (R Z5481 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2362,Z6031,Z2362,Z2362⟩,⟨Z3210,(R (R Z7218 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨Z594,(R (R Z4657 u42 42) u106 106),Z594,Z594⟩,⟨Z1513,(R Z5599 u102 102),Z1513,Z1513⟩,⟨(R u113 Z2621 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3300 127),Z7658,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4883 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,Z5730,Z1813,Z1813⟩,⟨(R u63 Z2811 63),Z6595,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3598⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3843,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1158 88),(R (R Z5038 u42 42) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2133 u106 106),(R (R Z5840 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u44 Z3083 44),Z7015,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z406,Z4462,Z406,Z406⟩,⟨Z1395,(R (R Z5512 u90 90) u102 102),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6079,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,(R (R Z7240 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4736,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5632 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6230 u18 18) u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3359,Z7733,Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4957 u102 102),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1875,Z5752,Z1875,Z1875⟩,⟨(R Z2881 u24 24),Z6691,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4962,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1896,(R (R Z5757 u36 36) u102 102),Z1896,Z1896⟩,⟨Z2886,Z6721,Z2886,Z2886⟩⟩,⟨⟨Z185,Z3861,Z185,Z185⟩,⟨Z1168,Z5044,Z1168,Z1168⟩,⟨(R u44 Z2197 44),(R (R Z5845 u42 42) u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3091 44),(R (R Z7038 u18 18) u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4498,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R Z5519 u90 90),Z1404,Z1404⟩,⟨(R Z2478 u40 40),Z6094,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4743,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),Z5640,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2684,Z6311,Z2684,Z2684⟩,⟨Z3395,Z7747,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R Z4982 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1941,(R Z5776 u36 36),Z1941,Z1941⟩,⟨(R u49 Z2932 49),(R (R Z6762 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3998,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1245,(R Z5426 u90 90),Z1245,Z1245⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),Z5871,(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u63 Z3127 63),Z7148,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R (R Z4554 u36 36) u102 102),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨(R Z1443 u90 90),(R (R (R Z5542 u36 36) u90 90) u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2531 113),Z6139,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4820 u90 90),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5674 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z6455,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3517⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3758,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1023,(R (R Z5005 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u104 Z2009 104),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2988 u42 42),(R (R Z6909 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4074,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,(R Z5465 u36 36),Z1295,Z1295⟩,⟨Z2339,Z5994,Z2339,Z2339⟩,⟨Z3194,(R (R Z7192 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),(R Z4610 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2569 113),(R (R Z6182 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),Z7630,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4864 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),(R Z5714 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2774,Z6547,Z2774,Z2774⟩,Z3560⟩⟩,⟨⟨⟨Z146,Z3813,Z146,Z146⟩,⟨(R u22 Z1096 22),(R Z5023 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2081 104),(R (R Z5820 u42 42) u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3049 127),Z6992,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4402 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1371,(R (R Z5488 u42 42) u106 106),Z1371,Z1371⟩,⟨Z2377,Z6055,Z2377,Z2377⟩,⟨Z3215,(R (R Z7227 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z612,(R (R Z4668 u42 42) u106 106),Z612,Z612⟩,⟨Z1530,Z5606,Z1530,Z1530⟩,⟨(R u113 Z2633 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3320,Z7685,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4888 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1848,(R (R Z5735 u42 42) u106 106),Z1848,Z1848⟩,⟨(R u127 Z2837 127),Z6622,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4968 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R (R (R Z5761 u36 36) u42 42) u106 106),Z1913,Z1913⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6746,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5050,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2230,(R (R Z5849 u42 42) u106 106),Z2230,Z2230⟩,⟨Z3106,(R (R Z7043 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z440 65),(R Z4514 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2509 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R (R Z7254 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4799 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u88 Z1646 88),Z5649,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2690,Z6338,Z2690,Z2690⟩,⟨Z3412,Z7774,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z4988,Z969,Z969⟩,⟨(R Z1945 u40 40),(R Z5784 u36 36),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2946 113),Z6846,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4014 u102 102),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1260,Z5435,Z1260,Z1260⟩,⟨Z2300,Z5954,Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z4562 u36 36) u42 42) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1470,(R (R Z5546 u36 36) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z6148,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 Z719 78),Z4832,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R Z1735 u36 36),(R (R Z5687 u42 42) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2743 113),Z6487,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1049,Z5010,Z1049,Z1049⟩,⟨(R u104 Z2061 104),(R Z5803 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2992,(R (R Z6915 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4096 u42 42) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1304,(R Z5471 u36 36),Z1304,Z1304⟩,⟨Z2344,Z6006,Z2344,Z2344⟩,⟨Z3199,(R (R Z7198 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨Z565,Z4634,Z565,Z565⟩,⟨Z1501,(R (R (R Z5570 u42 42) u90 90) u106 106),Z1501,Z1501⟩,⟨(R u113 Z2575 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3293 127),Z7639,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4869 u42 42) u102 102) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R (R (R Z5718 u42 42) u102 102) u106 106),Z1796,Z1796⟩,⟨(R Z2801 u86 86),Z6563,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3828,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5028 u102 102),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2104 u42 42),Z5824,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),Z6999,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4422,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1387,(R (R Z5492 u42 42) u106 106),Z1387,Z1387⟩,⟨(R (R Z2395 u102 102) u106 106),Z6063,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3219,(R (R Z7232 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R Z616 u108 108),Z4694,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5613 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,(R (R Z6220 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3325,Z7695,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z764 15),Z4894,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1856 104),Z5742,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2847 127),Z6659,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4973 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),(R (R (R Z5768 u36 36) u42 42) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2900 88),(R (R Z6752 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5054,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2238 u108 108),Z5853,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3115,(R (R Z7049 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4528 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R (R Z5533 u90 90) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2518 49),Z6119,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z707 78),(R (R Z4806 u42 42) u106 106),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1655,(R (R Z5656 u42 42) u106 106),Z1655,Z1655⟩,⟨Z2700,Z6412,Z2700,Z2700⟩,⟨Z3460,Z7852,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),(R Z4993 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,(R (R (R Z5789 u42 42) u102 102) u106 106),Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z6900,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4030,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1283 u90 90),(R (R Z5447 u42 42) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2318,(R (R Z5963 u18 18) u82 82),Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4578 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,(R (R (R (R Z5552 u42 42) u90 90) u102 102) u106 106),Z1480,Z1480⟩,⟨Z2541,Z6163,Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z7368,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u78 Z723 78),(R Z4849 u36 36),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5691 u42 42) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2753,Z6504,Z2753,Z2753⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5014 u36 36) u42 42) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2065 104),(R Z5812 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6971,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1314 u18 18),(R Z5475 u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2350,Z6023,Z2350,Z2350⟩,⟨Z3203,(R (R Z7215 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4652 u42 42) u106 106),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1507,(R Z5581 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2598 49),(R (R Z6196 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3297 127),Z7644,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4879,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z5723 u102 102),Z1808,Z1808⟩,⟨(R (R Z2805 u86 86) u102 102),Z6572,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3591⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3832,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1153 u24 24),Z5035,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2109,Z5834,Z2109,Z2109⟩,⟨Z3068,Z7010,Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4450,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1392,Z5504,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6071,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,(R (R Z7237 u18 18) u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z631 15),Z4722,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5621 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6226 u18 18) u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3351,Z7730,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z768 15),Z4953,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1868 u108 108),Z5749,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2855,Z6668,Z2855,Z2855⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z4977 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R (R (R Z5772 u36 36) u42 42) u106 106),Z1931,Z1931⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6756 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z5421 u36 36) u90 90),Z1235,Z1235⟩,⟨(R u44 Z2249 44),Z5862,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3121 u108 108),Z7116,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z459,Z4542,Z459,Z459⟩,⟨(R u84 Z1437 84),(R Z5538 u90 90),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2527 113),Z6131,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4813 u90 90),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5665 u36 36) u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),Z6439,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5001,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5794 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2969,(R (R Z6905 u18 18) u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z302 15),Z4046,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1289,Z5460,Z1289,Z1289⟩,⟨Z2328,Z5979,Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4595 u42 42) u102 102) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1491,(R (R Z5558 u90 90) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2546 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3269 63),Z7432,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4859 u36 36) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5710 u36 36) u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2767,Z6530,Z2767,Z2767⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R Z5018 u36 36),Z1075,Z1075⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5816 u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨(R Z374 u24 24),(R Z4370 u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,Z5482,Z1364,Z1364⟩,⟨(R Z2369 u42 42),(R (R Z6034 u18 18) u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3211,(R (R Z7219 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z599,(R (R Z4659 u42 42) u106 106),Z599,Z599⟩,⟨(R u22 Z1515 22),Z5600,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2622 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3316,Z7663,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4884 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,Z5731,Z1814,Z1814⟩,⟨(R u63 Z2814 63),Z6600,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3847,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1159 88),(R (R Z5039 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2134 u106 106),(R (R Z5841 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u44 Z3085 44),Z7025,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4466,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6080,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,(R (R Z7242 u18 18) u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4737 u90 90),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1606,(R (R Z5633 u42 42) u106 106),Z1606,Z1606⟩,⟨Z2678,(R (R Z6231 u18 18) u82 82),Z2678,Z2678⟩,⟨Z3380,Z7739,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4958,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1885,(R (R Z5753 u36 36) u102 102),Z1885,Z1885⟩,⟨(R (R Z2882 u24 24) u40 40),Z6694,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4964,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,(R (R Z5758 u36 36) u102 102),Z1897,Z1897⟩,⟨(R u104 Z2888 104),Z6723,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u84 Z186 84),Z3864,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1181,Z5046,Z1181,Z1181⟩,⟨(R u44 Z2198 44),(R (R Z5846 u42 42) u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3093,(R (R Z7040 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z429,Z4502,Z429,Z429⟩,⟨Z1406,(R Z5520 u90 90),Z1406,Z1406⟩,⟨(R u104 Z2494 104),Z6095,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3235 63),(R (R Z7248 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4744 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),Z5642,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2687,Z6315,Z2687,Z2687⟩,⟨Z3397,Z7757,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z951 84),Z4983,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1942,(R Z5777 u36 36),Z1942,Z1942⟩,⟨Z2935,(R (R Z6763 u18 18) u82 82),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z239 65),Z4002,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R Z5427 u90 90),Z1254,Z1254⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5872,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u63 Z3128 63),Z7150,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R (R Z4555 u36 36) u102 102),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1447,(R (R Z5543 u36 36) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6140,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4822 u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1712,(R Z5676 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z6456,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u22 Z1025 22),Z5006,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2010 104),(R (R (R Z5799 u42 42) u102 102) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2989 u42 42),(R (R Z6911 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z4078,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1298,(R (R (R Z5466 u36 36) u42 42) u106 106),Z1298,Z1298⟩,⟨Z2341,Z5995,Z2341,Z2341⟩,⟨Z3195,(R (R Z7193 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R Z4618 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2570 113),(R (R Z6184 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3274 63),Z7633,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4866 u36 36),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1788 u36 36),(R Z5715 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2781,Z6548,Z2781,Z2781⟩,Z3563⟩⟩,⟨⟨⟨Z152,Z3823,Z152,Z152⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R Z5025 u102 102),(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5821 u42 42) u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z3050 127),Z6993,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4406 u90 90),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1376,(R (R Z5489 u42 42) u106 106),Z1376,Z1376⟩,⟨(R u78 Z2378 78),Z6056,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3216,(R (R Z7228 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4670 u42 42) u106 106),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u78 Z1536 78),Z5607,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u113 Z2634 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3321,Z7687,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),Z4889,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1850 104),(R (R Z5736 u42 42) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2840 127),Z6623,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4969 u36 36) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5762 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2897 104),(R (R Z6748 u18 18) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z199 1),Z3874,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1217 88),Z5051,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2235,(R (R Z5850 u42 42) u106 106),Z2235,Z2235⟩,⟨Z3108,(R (R Z7044 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),(R Z4518 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1420 u20 20),(R Z5529 u90 90),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2511 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R (R Z7255 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u78 Z704 78),Z4802,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u88 Z1647 88),Z5650,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u84 Z2691 84),Z6339,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3413,Z7806,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4989,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1947 u40 40),(R Z5785 u36 36),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2947 113),Z6861,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z251,Z4018,Z251,Z251⟩,⟨Z1273,(R (R Z5436 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2303,Z5955,Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R (R (R Z4564 u36 36) u42 42) u106 106),Z512,Z512⟩,⟨Z1471,(R (R Z5547 u36 36) u90 90),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6155,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3262 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u78 Z720 78),Z4834,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5688 u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2744 113),Z6492,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,Z5011,Z1063,Z1063⟩,⟨(R u104 Z2062 104),(R Z5805 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3002,(R (R Z6916 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),Z4097,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1307,(R Z5472 u36 36),Z1307,Z1307⟩,⟨Z2345,Z6007,Z2345,Z2345⟩,⟨Z3200,(R (R Z7199 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z579,Z4638,Z579,Z579⟩,⟨(R u22 Z1502 22),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2593 u82 82),(R (R Z6192 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3294 127),Z7640,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4872 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,(R Z5720 u102 102),Z1797,Z1797⟩,⟨(R (R Z2802 u86 86) u102 102),Z6564,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3829,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R Z5029 u42 42) u106 106),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨(R Z2105 u42 42),Z5828,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),Z7000,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4426,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1388,(R (R Z5493 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2401,Z6064,Z2401,Z2401⟩,⟨Z3220,(R (R Z7234 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z617 u108 108),Z4706,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5615 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R (R Z6222 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3326,Z7708,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z765 15),Z4899,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1857 104),Z5743,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2849 127),Z6662,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4974 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R (R Z5769 u36 36) u42 42) u106 106),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6753 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5055,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2240 u108 108),Z5857,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3118 u108 108),(R (R Z7050 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4530,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1428 84),(R (R (R Z5535 u42 42) u90 90) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2524 49),Z6122,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),(R (R Z7263 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z708 78),Z4807,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5659,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6419,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1005 84),(R (R Z4995 u42 42) u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1998 u40 40),(R Z5790 u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4034,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1285 u90 90),(R Z5454 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2319,(R (R Z5964 u18 18) u82 82),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4590 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,(R (R Z5553 u90 90) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2542 49),Z6164,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z7397,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4852 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5692 u42 42) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2756,Z6512,Z2756,Z2756⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z5015 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2073 104),(R Z5813 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6972,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4118,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z5477 u102 102),Z1341,Z1341⟩,⟨Z2351,Z6028,Z2351,Z2351⟩,⟨Z3208,(R (R Z7216 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4654 u42 42) u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u22 Z1509 22),(R Z5585 u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2606 49),(R (R Z6198 u18 18) u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3298 127),Z7648,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4881,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z5724 u102 102),Z1809,Z1809⟩,⟨Z2806,Z6579,Z2806,Z2806⟩,Z3593⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3837,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1154 u24 24),(R (R Z5036 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z5838 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,Z7012,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4454,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1393,(R Z5510 u90 90),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6072,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,(R (R Z7238 u18 18) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),Z4726,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5623 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6227 u18 18) u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3352,Z7731,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4955,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨Z2859,Z6670,Z2859,Z2859⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z4978 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1932,(R (R (R Z5773 u36 36) u42 42) u106 106),Z1932,Z1932⟩,⟨Z2912,(R (R Z6758 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R (R Z5422 u90 90) u102 102),Z1236,Z1236⟩,⟨(R u44 Z2252 44),Z5863,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3122 u108 108),Z7129,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4546,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨(R u84 Z1438 84),(R Z5539 u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2528 113),Z6132,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R (R Z7270 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z712 78),(R Z4814 u90 90),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5668 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z6443,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5002 u36 36),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2004 104),(R Z5795 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2972,(R (R Z6906 u18 18) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z305 15),Z4061,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1291,Z5462,Z1291,Z1291⟩,⟨Z2329,Z5983,Z2329,Z2329⟩,⟨Z3175,(R (R Z7189 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4596 u42 42) u102 102) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1492,(R (R (R Z5559 u42 42) u90 90) u106 106),Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3270 63),Z7442,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4861 u36 36) u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5711 u36 36),Z1765,Z1765⟩,⟨(R u22 Z2768 22),Z6535,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1084 22),(R Z5019 u36 36),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5817 u42 42) u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 Z3025 63),Z6982,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4374 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,Z5484,Z1366,Z1366⟩,⟨(R (R Z2370 u14 14) u42 42),(R (R Z6035 u18 18) u82 82),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3212,(R (R Z7224 u18 18) u82 82),Z3212,Z3212⟩⟩,⟨⟨Z602,(R (R Z4660 u42 42) u106 106),Z602,Z602⟩,⟨(R u22 Z1518 22),(R (R Z5601 u42 42) u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2623 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,Z7665,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4885 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R (R Z5732 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u63 Z2815 63),Z6608,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3614⟩⟩,⟨⟨⟨Z182,Z3848,Z182,Z182⟩,⟨(R u88 Z1161 88),(R (R Z5040 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R (R Z5842 u42 42) u106 106),Z2135,Z2135⟩,⟨Z3086,Z7032,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4470,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,(R Z5516 u90 90),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6086,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,(R (R Z7244 u18 18) u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4738,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1627 u24 24),(R (R Z5634 u42 42) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2681,(R (R Z6232 u18 18) u82 82),Z2681,Z2681⟩,⟨Z3392,Z7742,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4959 u42 42) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1892,(R (R (R (R Z5754 u36 36) u42 42) u102 102) u106 106),Z1892,Z1892⟩,⟨(R (R Z2883 u24 24) u40 40),Z6695,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z794 79),Z4965,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1911,(R (R Z5759 u36 36) u102 102),Z1911,Z1911⟩,⟨(R u88 Z2889 88),Z6729,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u84 Z187 84),Z3866,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5047,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2215,(R (R Z5847 u42 42) u106 106),Z2215,Z2215⟩,⟨Z3099,(R (R Z7041 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z434 65),Z4506,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5521 u90 90),Z1407,Z1407⟩,⟨(R u104 Z2495 104),Z6096,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3238 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4747,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1643 88),Z5647,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u84 Z2688 84),Z6319,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3399,Z7764,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),(R (R Z4984 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1943,(R Z5779 u36 36),Z1943,Z1943⟩,⟨(R u113 Z2940 113),Z6827,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,Z4006,Z244,Z244⟩,⟨Z1256,(R Z5430 u90 90),Z1256,Z1256⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),(R (R Z5886 u18 18) u82 82),(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u63 Z3137 63),Z7168,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4558 u36 36),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1452,(R (R (R (R Z5544 u36 36) u42 42) u90 90) u106 106),Z1452,Z1452⟩,⟨(R u113 Z2534 113),Z6146,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4823 u90 90),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5679 u102 102),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2738 113),Z6463,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1026 22),Z5008,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2015,(R (R (R Z5800 u42 42) u102 102) u106 106),Z2015,Z2015⟩,⟨(R Z2990 u42 42),(R (R Z6913 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4082 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1300,(R Z5467 u36 36),Z1300,Z1300⟩,⟨Z2342,Z5999,Z2342,Z2342⟩,⟨Z3196,(R (R Z7194 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4622 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3291 127),Z7635,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4867 u36 36),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1789 u36 36),(R Z5716 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2790,Z6555,Z2790,Z2790⟩,Z3566⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R Z5026 u102 102),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z2083,(R (R Z5822 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z6995,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4410 u90 90),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1377,(R (R Z5490 u42 42) u106 106),Z1377,Z1377⟩,⟨(R u78 Z2384 78),Z6059,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3217,(R (R Z7229 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4672 u42 42) u106 106),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u78 Z1542 78),(R (R Z5608 u36 36) u102 102),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u113 Z2635 113),(R (R Z6218 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3322,Z7689,Z3322,Z3322⟩⟩,⟨⟨Z758,Z4890,Z758,Z758⟩,⟨(R u104 Z1851 104),(R (R Z5737 u42 42) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2841 127),Z6624,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4970 u90 90) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5764 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2898 88),(R (R Z6749 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),Z5052,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2236 u108 108),(R (R Z5851 u42 42) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3110,(R (R Z7045 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),Z4522,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1425 84),(R Z5531 u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2514 49),Z6107,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R (R Z7256 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4803 u36 36),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u88 Z1649 88),Z5652,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u84 Z2693 84),Z6408,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3418,Z7813,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4990,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1948 u40 40),(R Z5786 u36 36),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2952 113),Z6883,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4022 u42 42) u106 106),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1274,Z5441,Z1274,Z1274⟩,⟨Z2304,Z5959,Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4570 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R (R Z5548 u36 36) u90 90),Z1478,Z1478⟩,⟨(R u113 Z2538 113),Z6156,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u78 Z721 78),Z4836,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R Z1737 u42 42),(R (R Z5689 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2745 113),Z6496,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,(R (R Z5012 u36 36) u102 102),Z1065,Z1065⟩,⟨(R u104 Z2063 104),(R Z5807 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3012 u106 106),Z6934,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4105,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1310 u18 18),(R Z5473 u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2347,Z6015,Z2347,Z2347⟩,⟨Z3201,(R (R Z7200 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u44 Z580 44),Z4646,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1504,(R Z5573 u90 90),Z1504,Z1504⟩,⟨Z2594,(R (R Z6194 u18 18) u82 82),Z2594,Z2594⟩,⟨(R u127 Z3295 127),Z7641,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4874 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,(R Z5721 u102 102),Z1798,Z1798⟩,⟨(R (R Z2803 u86 86) u102 102),Z6568,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3830,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1129,Z5032,Z1129,Z1129⟩,⟨(R Z2107 u42 42),Z5831,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),Z7001,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4442 u42 42) u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1389,Z5495,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6066,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,(R (R Z7235 u18 18) u82 82),Z3221,Z3221⟩⟩,⟨⟨Z618,Z4714,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5618 u42 42) u102 102) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,(R (R Z6223 u18 18) u82 82),Z2658,Z2658⟩,⟨Z3327,Z7710,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z766 15),Z4903,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1860,Z5746,Z1860,Z1860⟩,⟨(R u127 Z2850 127),Z6663,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z4975 u90 90),Z917,Z917⟩,⟨Z1929,(R (R (R Z5770 u36 36) u42 42) u106 106),Z1929,Z1929⟩,⟨(R u88 Z2903 88),(R (R Z6754 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1228 88),Z5056,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2241,Z5859,Z2241,Z2241⟩,⟨Z3119,(R (R Z7051 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z452 65),Z4534,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),(R Z5536 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2525 113),Z6123,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z709 78),Z4811,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5662,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6428,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1006 84),Z4998,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1999 u40 40),(R Z5791 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4038,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R (R Z5457 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2326,Z5967,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4593 u42 42) u102 102) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1482,(R (R Z5555 u90 90) u102 102),Z1482,Z1482⟩,⟨(R u49 Z2543 49),Z6168,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z7412,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4855,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1761 u102 102),Z5703,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u22 Z2757 22),Z6522,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R Z5016 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2074 104),(R Z5814 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6974,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z349,(R (R Z4342 u42 42) u106 106),Z349,Z349⟩,⟨Z1343,(R Z5479 u102 102),Z1343,Z1343⟩,⟨Z2356,Z6030,Z2356,Z2356⟩,⟨Z3209,(R (R Z7217 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨Z593,(R (R Z4656 u42 42) u106 106),Z593,Z593⟩,⟨(R u22 Z1511 22),(R Z5598 u36 36),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2610 49),(R (R Z6199 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),Z7650,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4882,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,(R (R Z5725 u42 42) u106 106),Z1812,Z1812⟩,⟨(R u63 Z2808 63),Z6591,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3596⟩⟩,⟨⟨⟨Z176,Z3842,Z176,Z176⟩,⟨(R u88 Z1156 88),(R (R Z5037 u42 42) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2131 u106 106),(R (R Z5839 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u44 Z3079 44),Z7014,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4458,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1394,(R (R Z5511 u36 36) u90 90),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6078,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,(R (R Z7239 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4730,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5630,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6228 u18 18) u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3357,Z7732,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4956 u36 36),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1873,Z5751,Z1873,Z1873⟩,⟨(R Z2880 u40 40),Z6672,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z4980,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1933,(R Z5774 u36 36),Z1933,Z1933⟩,⟨(R u49 Z2920 49),(R (R Z6760 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3974,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1238,(R Z5423 u90 90),Z1238,Z1238⟩,⟨(R u44 Z2261 44),Z5869,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3123 u108 108),Z7133,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4550,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1439,(R Z5540 u90 90),Z1439,Z1439⟩,⟨(R u113 Z2529 113),Z6134,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4815 u90 90),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5670 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6448,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),(R Z5003 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2006 104),(R (R (R Z5796 u42 42) u102 102) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2978,(R (R Z6907 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),Z4063,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,Z5463,Z1292,Z1292⟩,⟨Z2330,Z5984,Z2330,Z2330⟩,⟨Z3177,(R (R Z7190 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R Z4602 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,(R Z5562 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2549 49),(R (R Z6175 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z7486,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4862 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,(R Z5712 u36 36),Z1783,Z1783⟩,⟨(R u22 Z2769 22),Z6539,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3555⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R u22 Z1085 22),(R Z5021 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5818 u42 42) u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3037 63),Z6984,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4378 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1369,Z5486,Z1369,Z1369⟩,⟨(R (R Z2371 u14 14) u42 42),(R (R Z6036 u18 18) u82 82),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3213,(R (R Z7225 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨Z603,(R (R Z4662 u42 42) u106 106),Z603,Z603⟩,⟨(R Z1523 u14 14),Z5604,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u113 Z2624 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,Z7676,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4886 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R (R Z5733 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6615,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3849,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1162 88),(R (R Z5041 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,(R (R Z5843 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u44 Z3087 44),Z7036,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4478 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1400,(R Z5517 u90 90),Z1400,Z1400⟩,⟨Z2454,Z6087,Z2454,Z2454⟩,⟨Z3229,(R (R Z7245 u18 18) u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z656 79),Z4740,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R (R Z5635 u42 42) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2682 84),Z6255,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3393,Z7744,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z790 79),Z4960,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1893,(R (R Z5755 u36 36) u102 102),Z1893,Z1893⟩,⟨(R (R Z2884 u24 24) u40 40),Z6703,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32318 ok32318)
