import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s33845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 125905424130181) (lf 8265123222106065813544) (lf 125905424130181) (lf 125905424130181)) (node (lf 12175328513094792527882) (lf 107764958036036) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 7231970451485188653106) (lf 16846250187) (lf 16846250187))) (node (node (lf 1663115) (lf 1335363) (lf 1663115) (lf 1663115)) (node (lf 7315234859) (lf 12214255668) (lf 7315234859) (lf 7315234859)) (node (lf 102157552558725185994768402) (lf 747672312182259720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576213) (lf 111063291478076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29139004465171) (lf 1117010368419266646) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 138553498501216) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 882786898073387028) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68726792364093) (lf 13959528528) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361557) (lf 8043555121041219354652) (lf 10537361557) (lf 10537361557)) (node (lf 68723570745373) (lf 936830092729516052) (lf 68723570745373) (lf 68723570745373)) (node (lf 778327) (lf 891802892078989348) (lf 778327) (lf 778327)) (lf 3326229))) (node (node (node (lf 1204363) (lf 3293533) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 963864884029063212) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832771269) (lf 13288333382) (lf 14832771269) (lf 14832771269)) (node (lf 16175194343) (lf 945853784188928050) (lf 16175194343) (lf 16175194343))) (node (node (lf 1417361) (lf 107213926858796) (lf 1417361) (lf 1417361)) (node (lf 131403384971431) (lf 1080977167783411764) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 7748569334452799012872) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986798647) (lf 12617351228) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 7600833256674315042832) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 8855446074954330406990) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 9932832788) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 134155183489116) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 131951865233436) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 882795693293994020) (lf 1564855) (lf 1564855)) (node (lf 9445746397716005126304) (lf 1098968476817391652) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162411))) (node (node (node (lf 1613957) (lf 3342701) (lf 1613957) (lf 1613957)) (node (lf 3825541129) (lf 7896161321232462676012) (lf 3825541129) (lf 3825541129)) (node (lf 113813078204559) (lf 990907373118521426) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175186128) (lf 8117450199120411656248) (lf 16175186128) (lf 16175186128))) (node (node (lf 11745222791) (lf 123156241842228) (lf 11745222791) (lf 11745222791)) (node (lf 7583670289) (lf 131953610063926) (lf 7583670289) (lf 7583670289)) (node (lf 64327403610181) (lf 7674584206371291693076) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950812216) (lf 13154058308) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416360585) (lf 116557896908816) (lf 12416360585) (lf 12416360585)) (node (lf 12416639145) (lf 9150566962934502342742) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 93469494558756) (lf 53332555816989) (lf 53332555816989)) (lf 2056415)) (node (node (lf 1826967) (lf 9150593952646429409308) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 105014769680426) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 945847187119161382) (lf 1892515) (lf 1892515)) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 837765192095268910) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965201) (lf 1826924) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 120958627840056) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (node (lf 1089973376418857106) (lf 119860995244116) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330671253) (lf 9002812830075578630164) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 120959567364166) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 9298140877041540218896) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 9298276029010826690656) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353243) (lf 7231970443788607258660) (lf 16980353243) (lf 16980353243)) (lf 17249050865)) (node (node (lf 352291) (lf 113260972589096) (lf 352291) (lf 352291)) (node (lf 5973270597) (lf 882810542942093372) (lf 5973270597) (lf 5973270597)) (node (lf 134155788124324) (lf 891806191956049962) (lf 134155788124324) (lf 134155788124324)) (lf 3375433)))) (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 1026913085091496068) (lf 9150593959243499175976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772278987) (lf 13154902084) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 103366038880306) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624500363) (lf 927831143100301328) (lf 13624500363) (lf 13624500363)) (node (lf 7315234853) (lf 954865381221548084) (lf 7315234853) (lf 7315234853)) (node (lf 133605092925651) (lf 97865662087176) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 114361826410556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182836931262867980292) (lf 6420169578360718196752) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524299797) (lf 7896161339924160348238) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951382) (lf 111060607123476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792886373586534460) (lf 115455969394770) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14832345243) (lf 10469408796) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021021) (lf 990896931314827284) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 114360215797796) (lf 1827031) (lf 1827031)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 100067101294636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120960239354052) (lf 990902975072010314) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943791) (lf 120958225186866) (lf 16040943791) (lf 16040943791))) (node (node (lf 1417373) (lf 963877534184423468) (lf 1417373) (lf 1417373)) (node (lf 1071961176664260774) (lf 1135023662652096564) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369477) (lf 9002956938666584981512) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 891820485607211076) (lf 16712130775) (lf 16712130775))) (node (node (lf 1499287) (lf 9150359758868735950864) (lf 1499287) (lf 1499287)) (node (lf 135802102669479) (lf 8855401042256591503444) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 990873289130475540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007735)) (node (node (lf 188431) (lf 8043735265026314502172) (lf 188431) (lf 188431)) (node (lf 581699) (lf 990882084351082532) (lf 581699) (lf 581699)) (node (lf 876647) (lf 101166210285606) (lf 876647) (lf 876647)) (lf 3359023))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 9298113870836938735660) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125297806) (lf 1564760) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 108863999754296) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 1369155862324903952) (lf 117660227125306) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 51132995510293) (lf 90169885884436) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554745) (lf 990899677409542212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101165808402580) (lf 131951059927056) (lf 101165808402580) (lf 101165808402580)) (node (lf 136351858475176) (lf 9298167937122211463254) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057749) (lf 7231925407792333471780) (lf 68725987057749) (lf 68725987057749)) (lf 2023615)) (node (node (lf 1318945) (lf 94569274638376) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 860290894866645042) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 11140956198) (lf 1990819) (lf 1990819)) (lf 3391803))) (node (node (node (lf 9731907719) (lf 3391869) (lf 9731907719) (lf 9731907719)) (node (lf 129204227498123) (lf 100067235512366) (lf 129204227498123) (lf 129204227498123)) (node (lf 14027448465) (lf 134153237332076) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415253) (lf 134152767569976) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (node (lf 31339638579221) (lf 138552693194836) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 9002839851673342902292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598971) (lf 936859779073704010) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 9150666003643397701648) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 882780300131205128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218709) (lf 103365099356196) (lf 139103322218709) (lf 139103322218709)) (lf 17248952545)) (node (node (lf 1400995) (lf 123156577386536) (lf 1400995) (lf 1400995)) (node (lf 5973270537) (lf 12819333180) (lf 5973270537) (lf 5973270537)) (node (lf 16040911015) (lf 945849386142416938) (lf 16040911015) (lf 16040911015)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 783720896652492844) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439435) (lf 107759388057668) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314407980) (lf 9002893911361545863218) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11611119755) (lf 10940022812) (lf 11611119755) (lf 11611119755)) (node (lf 11611234469) (lf 14362001460) (lf 11611234469) (lf 11611234469)) (node (lf 133604958691475) (lf 7748515291257270468616) (lf 133604958691475) (lf 133604958691475)) (node (lf 1117027414004498644) (lf 115461338054716) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840616371454885892) (lf 8264843985735028801552) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025196665124454420) (lf 8043744299713359953998) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401685) (lf 114359142055956) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719037) (lf 1098993765584830546) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684861589) (lf 1134992876326256668) (lf 12684861589) (lf 12684861589)) (node (lf 138551150198940) (lf 14966489108) (lf 138551150198940) (lf 138551150198940)) (node (lf 106390194929471084095537232) (lf 8117513238520078680100) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 117659287601196) (lf 2751782949) (lf 2751782949)) (node (lf 43435743043599) (lf 945870277333106768) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 7231970454783723536440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 1116987276527599660) (lf 5301739535) (lf 5301739535)) (node (lf 3154485289) (lf 1008926169741606964) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045651) (lf 1098953083654438920) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 114362363281476) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 9664102416) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 8855419056655101018196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 6567788577942053109796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457138689183988937637950)) (node (node (lf 1319055) (lf 8265105201110486532124) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 105014367191076) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 9002857875967457067046) (lf 1892581) (lf 1892581)) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513416) (lf 8265123224305089069100) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223439) (lf 134153237332056) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 114361557975096) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956873) (lf 14228676692) (lf 9731956873) (lf 9731956873)) (node (lf 92487031301390908245950482) (lf 136351925076026) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400518164) (lf 91269397528596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315284664) (lf 1098986069003436100) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 7896134284241535614992) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8855446081551400173658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861204) (lf 97867541135396) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2105473)) (node (node (lf 1319069) (lf 954855485616848936) (lf 1319069) (lf 1319069)) (node (lf 127007486173319) (lf 105015306551346) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693637) (lf 9002839863767970807850) (lf 7315693637) (lf 7315693637)) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 3539325) (lf 92918464454789) (lf 92918464454789)) (node (lf 6862972516324592599178) (lf 117659421818926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079633) (lf 81372987424776) (lf 16175079633) (lf 16175079633)) (node (lf 66528306044981) (lf 8117450201319434911804) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161191059) (lf 1008919579315667022) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299827) (lf 136353804124246) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653250196) (lf 8117414150532183326740) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846250171) (lf 8117513262709334491216) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 7822176177757792567324) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 9127583752) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353237) (lf 7674728330355460833316) (lf 16980353237) (lf 16980353237)) (lf 3326211)) (node (node (lf 29140078338053) (lf 8265069178910537269288) (lf 29140078338053) (lf 29140078338053)) (node (lf 5973352457) (lf 1098983325056270396) (lf 5973352457) (lf 5973352457)) (node (lf 1108016365720617126) (lf 1098971775352274986) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 8264925065921484406828) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712331) (lf 108857557303359) (lf 1712331) (lf 1712331)) (node (lf 7584211023) (lf 7748569357542543196210) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611021445) (lf 11274616867) (lf 11611021445) (lf 11611021445)) (node (lf 1433647) (lf 16643981364) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 9002893888271801679880) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147507) (lf 1098981670956761148) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312389) (lf 7600815242275805528080) (lf 10537312389) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 9298122896727891165262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 115458653700116) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345000124) (lf 884824) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615939732) (lf 116558702215196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 860285396368900132) (lf 516155) (lf 516155)) (node (lf 106390194929471083827036192) (lf 1098968476817227812) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 136350985551916) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967751) (lf 13959422032) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194641) (lf 846777892263657528) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745239183) (lf 1008901984982138926) (lf 11745239183) (lf 11745239183)) (node (lf 7583686697) (lf 113261912113206) (lf 7583686697) (lf 7583686697)) (node (lf 64327135158293) (lf 6567779561946705330196) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 115461874925636) (lf 2039929) (lf 2039929))) (node (node (lf 12416376981) (lf 1080943082922737680) (lf 12416376981) (lf 12416376981)) (node (lf 31339772813353) (lf 9298167936022699835476) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 6936741473815424745508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105567)) (node (node (lf 1269903) (lf 8855419025868775440412) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 860290894329774122) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876131) (lf 108862791794726) (lf 1876131) (lf 1876131)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 9298167914032467279916) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412305) (lf 120953527591004) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 9002956965054864048184) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940553) (lf 14631329882) (lf 14026940553) (lf 14026940553)) (node (lf 133603213598867) (lf 123159127523406) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319301) (lf 7231925398996240449556) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056315) (lf 9002947965552190685254) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 8043744265628499492880) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 9298239996915272777818) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 7674674287159932289060) (lf 123709890977949) (lf 123709890977949)) (lf 8658034801)) (node (node (lf 1843361) (lf 100066832859176) (lf 1843361) (lf 1843361)) (node (lf 1035941177349128326) (lf 105015306715186) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 882798991359115306) (lf 6778560549) (lf 6778560549)) (lf 3227973))) (node (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 136351119769646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670224) (lf 738665111585325064) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 112434528969722038816768052) (lf 8117459208518689669180) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161240211) (lf 1008922875703066708) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 136354072559706) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426781003847) (lf 7748515297854340235284) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732084845) (lf 114356457766992) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 9150341751067296202780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 860285395295158292) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344028) (lf 107763145932836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3457297)) (node (node (lf 88255274414891845003001860) (lf 9150539916047970631720) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 936856487451033668) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 828760193877082162) (lf 7315742763) (lf 7315742763)) (lf 3490127))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 8855419032465845207080) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328519691862294538) (lf 107758515585092) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 7674692309255023198258) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 954863182198259764) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020455122562727954) (lf 93467615510536) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 909830486070214716) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004465157) (lf 1008926174237950042) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864341) (lf 136355548954736) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 9002893894868871446548) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 134154378182736) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914386186389) (lf 9297933718055750565916) (lf 103914386186389) (lf 103914386186389)) (node (lf 11658900734477227950124) (lf 945860935041040404) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 778319) (lf 108862657576996) (lf 778319) (lf 778319)) (lf 3375389))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 1008900880973856812) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712325) (lf 14966898758) (lf 1712325) (lf 1712325)) (node (lf 16175194319) (lf 990889780731117618) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611119749) (lf 11543085091) (lf 11611119749) (lf 11611119749)) (node (lf 131403384971407) (lf 1135020364117164084) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 114358336749576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 134153036005436) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 7895981161854204739600) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 9150593980134220103758) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 81371108933652) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 1098999263142969436) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 136349911810076) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 945860936114782244) (lf 1564847) (lf 1564847)) (node (lf 1153045214564843680) (lf 6936741474914936373286) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 8043735273822407524396) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532684431) (lf 14093639762) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541456) (lf 107764488110136) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706439) (lf 12215148598) (lf 13892706439) (lf 13892706439)) (node (lf 7583637521) (lf 136351656640566) (lf 7583637521) (lf 7583637521)) (node (lf 48933972254741) (lf 7748371182666264117268) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466033208) (lf 107759388000324) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458889) (lf 117657408552976) (lf 12416458889) (lf 12416458889)) (node (lf 136901614297257) (lf 9298140915524447191126) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605909) (lf 9002776810074652622884) (lf 68725718605909) (lf 68725718605909)) (lf 2056383)) (node (node (lf 1564815) (lf 9298167905236374257692) (lf 1564815) (lf 1564815)) (node (lf 5839118407) (lf 990896932791222314) (lf 5839118407) (lf 5839118407)) (node (lf 1990891) (lf 990883183661350950) (lf 1990891) (lf 1990891)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 11677368366) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192721) (lf 16376127604) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 990893080339775544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 16643981347) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 123159530176596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 6936804515414115024916) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599027) (lf 990900776921169990) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 8855446040869469945872) (lf 14698127515) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 9298276037806919712880) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853149) (lf 7674692301558441803812) (lf 14832853149) (lf 14832853149)) (lf 17249050849)) (node (node (lf 417827) (lf 116559507521576) (lf 417827) (lf 417827)) (node (lf 4765294601) (lf 909832140706365500) (lf 4765294601) (lf 4765294601)) (node (lf 1892455) (lf 111062083518506) (lf 1892455) (lf 1892455)) (lf 3424585)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 9298167911833444024360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772377291) (lf 13154115652) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930605) (lf 9002857882564526833714) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537279627) (lf 1008895936393117712) (lf 10537279627) (lf 10537279627)) (node (lf 7315365933) (lf 1008908577555300404) (lf 7315365933) (lf 7315365933)) (node (lf 118211795902611) (lf 101164197019656) (lf 118211795902611) (lf 118211795902611)) (node (lf 9298276040563618513108) (lf 936852083834486844) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046450943836164) (lf 6862891436130552741904) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 64324987297813) (lf 8043735292514105196622) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 7748569341049868779540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067245789) (lf 1098993765584666706) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805813397) (lf 963856087936040988) (lf 10805813397) (lf 10805813397)) (node (lf 139100905906333) (lf 990873288258060308) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827023) (lf 936838889694953508) (lf 1827023) (lf 1827023)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 102266124582956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 13557555274) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 990889781804892210) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479498884) (lf 1008900885470511148) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 1071961176664260750) (lf 981902372551442484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610195) (lf 990866690986934280) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130743) (lf 111063828348996) (lf 16712130743) (lf 16712130743))) (node (node (lf 1761431) (lf 95667175669776) (lf 1761431) (lf 1761431)) (node (lf 135801968418983) (lf 9150548947436481200212) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 9003001981259928535060) (lf 121510733439179) (lf 121510733439179)) (lf 1007711)) (node (node (lf 86441664369572614215221262) (lf 8265096193911231774748) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 12819136548) (lf 614467) (lf 614467)) (node (lf 942183) (lf 7674692302657953431590) (lf 942183) (lf 942183)) (lf 3408175))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 8265105209906579554348) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092566125265038) (lf 778328) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 111063023042616) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973577) (lf 13825761358) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 738671709997269012) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283577) (lf 9003002007648207601732) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101165137297544) (lf 136349106503696) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 9150666042126304673878) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 7674647265562168016932) (lf 53332555767837) (lf 53332555767837)) (lf 1958111)) (node (node (lf 2214830097) (lf 95668786282536) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 882810542271004722) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 134151559610406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082649227) (lf 102266258800686) (lf 102816082649227) (lf 102816082649227)) (node (lf 132506252353743) (lf 7231790284410349322248) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727329415221) (lf 1098979471933669432) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864371) (lf 119861129461846) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 7231970434992514236436) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315739) (lf 114362765934666) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 756690502795198492) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 891787499385962504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 846766897147379748) (lf 16980386013) (lf 16980386013)) (lf 3285391)) (node (node (lf 1466531) (lf 131952670539816) (lf 1466531) (lf 1466531)) (node (lf 5973352517) (lf 12617244732) (lf 5973352517) (lf 5973352517)) (node (lf 16577781959) (lf 11409227818) (lf 16577781959) (lf 16577781959)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 6715398563727063498796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 1098986074036666436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590572) (lf 891810588660383794) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1286283) (lf 13087506460) (lf 1286283) (lf 1286283)) (node (lf 12684992683) (lf 14630469684) (lf 12684992683) (lf 12684992683)) (node (lf 133605361377491) (lf 882780299661443080) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 9002956967253887303740) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981059645553156100) (lf 9297861653864642740240) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93091568025198314593222676) (lf 8265105228598277226574) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288983) (lf 9002947938064399990804) (lf 6510288983) (lf 6510288983)) (node (lf 139104664395965) (lf 14764703832) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832345237) (lf 100066027552796) (lf 14832345237) (lf 14832345237)) (node (lf 1135011022429847708) (lf 105013293449236) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106389051217826615441096736) (lf 990882084149723172) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 119858310889516) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 114355585351760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 7674692312553558081592) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 1116999921515298860) (lf 5301985295) (lf 5301985295)) (node (lf 3154485265) (lf 1080987063388209204) (lf 3154485265) (lf 3154485265)) (node (lf 51132995624981) (lf 120955406614536) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 936856481880997956) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 954842291477315600) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 9150566961834990714964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 6936723459416915230756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105595)) (node (node (lf 1564833) (lf 9150548916650155622428) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 1098983323445657636) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 882796792335859750) (lf 1925349) (lf 1925349)) (lf 3326257))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (node (lf 101166412497032) (lf 9298140892434703007788) (lf 101166412497032) (lf 101166412497032)) (node (lf 7583965263) (lf 14765514844) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 9002947957855609290808) (lf 16846332147) (lf 16846332147))) (node (node (lf 14026940559) (lf 14362632278) (lf 14026940559) (lf 14026940559)) (node (lf 102816619585683) (lf 138550948364346) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785989) (lf 7231889370199221420052) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905708437688) (lf 111063962566726) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1946378259) (lf 8265069165716397735952) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 9150593986731289870426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890978005) (lf 9002812838871671652388) (lf 123709890978005) (lf 123709890978005)) (lf 8658067577)) (node (node (lf 10805813393) (lf 1008898681950601256) (lf 10805813393) (lf 10805813393)) (node (lf 127008023044231) (lf 990896933328093234) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 103365502009386) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 11342520453) (lf 3359103) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695816810658) (lf 119858445107246) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101206673) (lf 7231862342004387381256) (lf 15101206673) (lf 15101206673)) (node (lf 66528305913909) (lf 107764756545596) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 1080977171206242382) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 138552827412566) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 103364025614356) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 9002956978249003581520) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 8043537106642709839900) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 14966390792) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832803997) (lf 7748515306650433257508) (lf 14832803997) (lf 14832803997)) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 8855364989270316662824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477229061658427460) (lf 891820484734795844) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1925227) (lf 6936804531906789441586) (lf 1925227) (lf 1925227)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 819749693805723692) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832722117) (lf 108858027212870) (lf 14832722117) (lf 14832722117)) (node (lf 7584210991) (lf 936846584934170674) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187973) (lf 11275624488) (lf 1187973) (lf 1187973)) (node (lf 3154468903) (lf 16912449588) (lf 3154468903) (lf 3154468903)) (node (lf 8929206034056162730178) (lf 108860778528776) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 120958896275516) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 8264898028930557345808) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407855654) (lf 8265123242996786741326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769429) (lf 945837292856688660) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153060609606779068) (lf 16375513176) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270363) (lf 117658213859356) (lf 270363) (lf 270363)) (node (lf 516151) (lf 860288694903832612) (lf 516151) (lf 516151)) (node (lf 1153045214564942032) (lf 120957285662756) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 3825541157) (lf 138550008840236) (lf 3825541157) (lf 3825541157)) (node (lf 114912858267791) (lf 14966980688) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323242064) (lf 9002857885863061717048) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892722831) (lf 1335348) (lf 13892722831) (lf 13892722831)) (node (lf 7583686673) (lf 116560447045686) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076869) (lf 6789140490831622602772) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528305946681) (lf 945863681135755332) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416376969) (lf 100065222246416) (lf 12416376969) (lf 12416376969)) (node (lf 66524279136309) (lf 9298276022413756923988) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 7305676355290286866468) (lf 1810525) (lf 1810525)) (lf 2105535)) (node (node (lf 1564827) (lf 9150566931048665137180) (lf 1564827) (lf 1564827)) (node (lf 15369674949) (lf 882810541734133802) (lf 15369674949) (lf 15369674949)) (node (lf 1925351) (lf 891803992932794406) (lf 1925351) (lf 1925351)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 9150666019036560490540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 1098999268176199772) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 990893079266000952) (lf 16577880243) (lf 16577880243))) (node (node (lf 14027071633) (lf 15033720928) (lf 14027071633) (lf 14027071633)) (node (lf 837769598262853778) (lf 131955220676686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 7674647256766074994708) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615731) (lf 990900775847395398) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107389979) (lf 8265105194513416765456) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 9298276025712291807322) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 101166076067876) (lf 14832853205) (lf 14832853205)) (lf 8658034785)) (node (node (lf 15100813457) (lf 102265856147496) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 12819300408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 107763548586026) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 1171595) (lf 3506559) (lf 1171595) (lf 1171595)) (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 90169080578056) (lf 1728595) (lf 1728595)) (node (lf 112434676543674628493180980) (lf 108864268189756) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161436819) (lf 1117009268907638868) (lf 14161436819) (lf 14161436819)) (node (lf 33538930286613) (lf 138553095848026) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 882786896731209748) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366109) (lf 1098992666073038928) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020239958042) (lf 9297915703657241051164) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33538661785629) (lf 860290892853379092) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 882795694166409252) (lf 1826911) (lf 1826911)) (lf 3178773)) (node (node (lf 88255274414894044026257412) (lf 9298113868637915480104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033081278475) (lf 936856481008582724) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 101167015591986) (lf 7181262891) (lf 7181262891)) (lf 3162451))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 774711505958748292) (lf 9298140890235679752232) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99740291233317385788735498) (lf 990899682979577924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498567338) (lf 846774592386596914) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624270987) (lf 9664225296) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723179) (lf 1135007169977434164) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222074355730) (lf 765686710691774472) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 936852082492309564) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46731190509573) (lf 1008926176385433690) (lf 46731190509573) (lf 46731190509573)) (node (lf 33538661720085) (lf 138554572243056) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 891794095985967124) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658288700) (lf 990907372917162066) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 95667980976156) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399599773) (lf 105013293285396) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843423) (lf 111061680865316) (lf 1843423) (lf 1843423)) (lf 3391773))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 1080958476085526572) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1810641) (lf 936859779543466058) (lf 1810641) (lf 1810641)) (node (lf 16175194287) (lf 11946098738) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286277) (lf 11544059948) (lf 1286277) (lf 1286277)) (node (lf 131403384938639) (lf 963886874261880884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 936823496532164616) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 1098981670956924988) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237139) (lf 8264916043329066860560) (lf 1237139) (lf 1237139)) (node (lf 135802102669491) (lf 8043744303011894837332) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 1098959680724205588) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 16375513196) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 138548935098396) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 105014367027236) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 93469628776486) (lf 843877) (lf 843877)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 8265096202707324796972) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 14966997074) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541456) (lf 882806689282687032) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892968591) (lf 13087719478) (lf 13892968591) (lf 13892968591)) (node (lf 1369119578441187344) (lf 138550679928886) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 64327403610133) (lf 738671708655091732) (lf 64327403610133) (lf 64327403610133)) (node (lf 13872528070710259286072) (lf 1098986069003272260) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 828750302433935496) (lf 119856431841296) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711622839) (lf 8855446079352376918102) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 6789203550022498926628) (lf 51133398294557) (lf 51133398294557)) (lf 2023663)) (node (node (lf 1826959) (lf 9298239962830412316700) (lf 1826959) (lf 1826959)) (node (lf 6912860231) (lf 12819185706) (lf 6912860231) (lf 6912860231)) (node (lf 1925315) (lf 11140792358) (lf 1925315) (lf 1925315)) (lf 3522871))) (node (node (node (lf 2751602697) (lf 3219847) (lf 2751602697) (lf 2751602697)) (node (lf 102815948431499) (lf 954858784151732270) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101206735) (lf 16375513183) (lf 15101206735) (lf 15101206735)) (node (lf 2007157) (lf 9003002001051137835064) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 16644333688) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286643) (lf 131955623329876) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 7674674278363839266836) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599019) (lf 13288439878) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 9150593946049359642640) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 1826879) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 846766895805202468) (lf 139103053766813) (lf 139103053766813)) (lf 17249018097)) (node (node (lf 1351843) (lf 117659019165736) (lf 1351843) (lf 1351843)) (node (lf 5973352519) (lf 945860937725395004) (lf 5973352519) (lf 5973352519)) (node (lf 7986798663) (lf 114360618450986) (lf 7986798663) (lf 7986798663)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 9298239969427482083368) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 14966882372) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 882803389405626418) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11611021451) (lf 1080953530431176720) (lf 11611021451) (lf 11611021451)) (node (lf 59927477723173) (lf 13825065012) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361361107) (lf 8117414143935113560072) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863588) (lf 9002947960054632546364) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981059645553156114) (lf 85771570872336) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 93091568025198314593337380) (lf 8265096221399022469198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 936830092259754004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 120960372670546) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914654638229) (lf 981870486713958428) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916332482716) (lf 12819005460) (lf 103916332482716) (lf 103916332482716)) (node (lf 1843297) (lf 9002947946860493013028) (lf 1843297) (lf 1843297)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 113261241024556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 13556768842) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 11946262578) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 1008923970718318644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369429) (lf 9127526408) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 7748569367438147846212) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 7895990169053459496976) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 9298122900026426048596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 9932996628) (lf 138003542139091) (lf 138003542139091)) (lf 1007679)) (node (node (lf 1319067) (lf 9298113862040845713436) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 11006631972) (lf 680003) (lf 680003)) (node (lf 942187) (lf 103365233573926) (lf 942187) (lf 942187)) (lf 3506479))) (node (node (node (lf 4765048839) (lf 3424627) (lf 4765048839) (lf 4765048839)) (node (lf 101166412513444) (lf 8855401020266358947884) (lf 101166412513444) (lf 101166412513444)) (node (lf 8781650092016033906830) (lf 1826904) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 909828287046959160) (lf 7718199347) (lf 7718199347))) (node (node (lf 5435957257) (lf 13826023502) (lf 5435957257) (lf 5435957257)) (node (lf 32439284441139) (lf 123157785346106) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 9002749779680795328532) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200477940) (lf 13154222148) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 101165808402568) (lf 138548129792016) (lf 101165808402568) (lf 101165808402568)) (node (lf 33539064487979) (lf 9298239994716249522262) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 7748434241857140441124) (lf 68725987057693) (lf 68725987057693)) (lf 1958079)) (node (node (lf 6509830173) (lf 837761893560385576) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 882803389875388466) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 7231925411090868355114) (lf 1876069) (lf 1876069)) (lf 3522875))) (node (node (node (lf 11342520455) (lf 3441021) (lf 11342520455) (lf 11342520455)) (node (lf 129205167055019) (lf 113261375242286) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085573265) (lf 7748299118475156291592) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867093) (lf 7748515319844572790844) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834789) (lf 123159664394326) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098995421161226388) (lf 7674692292762348781588) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315707) (lf 13556711498) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 6862945485923151052828) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 74773166751752) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 9002857874867945439268) (lf 15101304989) (lf 15101304989)) (lf 3293443)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (node (lf 5436383241) (lf 14966816828) (lf 5436383241) (lf 5436383241)) (node (lf 16577781927) (lf 93465736839210) (lf 16577781927) (lf 16577781927)) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 6862972516317008347180) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027415749) (lf 909835982755938374) (lf 14027415749) (lf 14027415749)) (node (lf 13429788193594314358828) (lf 108863597101106) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1417355) (lf 774711505823563816) (lf 1417355) (lf 1417355)) (node (lf 12684992677) (lf 15033172020) (lf 12684992677) (lf 12684992677)) (node (lf 120410953375891) (lf 107761266884616) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982748884) (lf 990895278289256508) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537312403) (lf 756683905725431824) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 8855401038958056620110) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 945837291514511380) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606975708) (lf 120953527566424) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121508719730837) (lf 102265050841116) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135011022429847708) (lf 1098983322371915796) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106390194929471084095537184) (lf 11006574628) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3227941))) (node (node (node (lf 1122437) (lf 3309923) (lf 1122437) (lf 1122437)) (node (lf 22542605918217) (lf 123156845821996) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 990906273606893648) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211053) (lf 8117414170323392626744) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956875) (lf 11678277678) (lf 9731956875) (lf 9731956875)) (node (lf 7583686701) (lf 1135030259721961524) (lf 7583686701) (lf 7583686701)) (node (lf 64327135158341) (lf 9127690248) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 945863679793578052) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 981863889644191760) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 9298140914424935563348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 747687704002871332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105591)) (node (node (lf 1826977) (lf 9298122869240100470812) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 12819152934) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 107763280150566) (lf 1990885) (lf 1990885)) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 14764728412) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 945857082723811384) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059465) (lf 14362894422) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 8265069188806141919290) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206611) (lf 6789203541226405904404) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754200477880) (lf 114362497499206) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1946378251) (lf 8855364976076177129488) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648939) (lf 9298167939321234718810) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 6936804524210208047140) (lf 15101305051) (lf 15101305051)) (lf 8658067569)) (node (node (lf 15100813469) (lf 1080956277062271016) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442498) (lf 12819251250) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 846770195682263082) (lf 7852564549) (lf 7852564549)) (lf 3178821))) (node (node (node (lf 11342585993) (lf 3383707) (lf 11342585993) (lf 11342585993)) (node (lf 8633859947400709554314) (lf 123156980039726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948497) (lf 7305649318299359805448) (lf 16174948497) (lf 16174948497)) (node (lf 68727329300533) (lf 9002893916859104002108) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161207443) (lf 963886881576763476) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 123159932829786) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 846758101054357524) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 990906273405534288) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478020867438799962132) (lf 8264898035527627112476) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064438813) (lf 860277698713649172) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 882795692824231972) (lf 139103053717661) (lf 139103053717661)) (lf 3375377)) (node (node (lf 88255274414894044227608610) (lf 7896161319033439420456) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1477229061658427400) (lf 909834889686761540) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 8255283307) (lf 7231952437086679138354) (lf 8255283307) (lf 8255283307)) (lf 3440975)))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 11543150636) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663173) (lf 990900776048754758) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 114361155321906) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119761) (lf 11274838056) (lf 11611119761) (lf 11611119761)) (node (lf 91277957943849737030778894) (lf 954876376337989684) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8043744303020015894674) (lf 891787500258377736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 990895279363031100) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 8855193839290336739344) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855638) (lf 9150566958536455831630) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 9002956945263654748180) (lf 8120901717) (lf 8120901717)) (node (lf 1139548161054572732) (lf 134148204101720) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270359) (lf 119857237147676) (lf 270359) (lf 270359)) (node (lf 516143) (lf 860290893927120932) (lf 516143) (lf 516143)) (node (lf 1013431976714698912) (lf 11006738468) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162407))) (node (node (node (lf 1220741) (lf 3244397) (lf 1220741) (lf 1220741)) (node (lf 2751766537) (lf 8265069181109560524844) (lf 2751766537) (lf 2751766537)) (node (lf 131405666967695) (lf 114356457824336) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753663541456) (lf 7748515317645549535288) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745222795) (lf 1597492) (lf 11745222795) (lf 11745222795)) (node (lf 3020234769) (lf 117659958689846) (lf 3020234769) (lf 3020234769)) (node (lf 64327672078421) (lf 6936714443421567451156) (lf 64327672078421) (lf 64327672078421)) (node (lf 13872528070710259515480) (lf 9002956971651933814852) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10805747849) (lf 102264245534736) (lf 10805747849) (lf 10805747849)) (node (lf 66524279136297) (lf 8265123247394833252438) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 7674611236765148987428) (lf 53332555817045) (lf 53332555817045)) (lf 2056439)) (node (node (lf 1237135) (lf 9298140883638609985564) (lf 1237135) (lf 1237135)) (node (lf 14295801989) (lf 882798991828877354) (lf 14295801989) (lf 14295801989)) (node (lf 1990887) (lf 114360350015526) (lf 1990887) (lf 1990887)) (lf 3506485))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 9298239971626505338924) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7584096337) (lf 1564780) (lf 7584096337) (lf 7584096337)) (node (lf 16846315731) (lf 12348751928) (lf 16846315731) (lf 16846315731))) (node (node (lf 114909770817673) (lf 15033983072) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089973376620322978) (lf 136353267253326) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470319253) (lf 801722103438393364) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615707) (lf 13288276038) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 8265123208911926280208) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 9150666047623862812768) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 828752498637864996) (lf 139103053766869) (lf 139103053766869)) (lf 8657969249)) (node (node (lf 303139) (lf 8855274917277769089064) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 12348809272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547813) (lf 882798992701292586) (lf 16443547813) (lf 16443547813)) (lf 3342661))) (node (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 3020251173) (lf 9150512897748741242926) (lf 3020251173) (lf 3020251173)) (node (lf 50033618231379) (lf 747672310840082440) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 891816087560699964) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 1008923975214694486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524332597) (lf 131956428636256) (lf 64325524332597) (lf 64325524332597)) (node (lf 65426781003799) (lf 8117450179329202356244) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329366077) (lf 120960238452816) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164998020038606868) (lf 774704901304713244) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570810925) (lf 882810540257738772) (lf 68723570810925) (lf 68723570810925)) (node (lf 794719) (lf 9002893903664964468772) (lf 794719) (lf 794719)) (lf 3277077)) (node (node (lf 95119098552453) (lf 8265105207707556298792) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175328519692063694914) (lf 945863686705791044) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 828760195219259442) (lf 16040943819) (lf 16040943819)) (lf 3227987))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 8412490009117514285188) (lf 8855446054063609479208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698537163) (lf 990899676537126980) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 8117414167024857743410) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476885643) (lf 13087408144) (lf 11476885643) (lf 11476885643)) (node (lf 4094009381) (lf 12482723892) (lf 4094009381) (lf 4094009381)) (node (lf 120410953392339) (lf 7231925392399170682888) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 8117504244514963456060) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801187861) (lf 1080987066810892384) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299813) (lf 138555109113976) (lf 64325524299813) (lf 64325524299813)) (node (lf 999917328870719638) (lf 108861583835156) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672121417788) (lf 14093582418) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12684861595) (lf 8855220867485170778140) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021037) (lf 81370236518420) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827035) (lf 936838888352776228) (lf 1827035) (lf 1827035)) (lf 3440925))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447522) (lf 1135001672419278892) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1810629) (lf 111063492919370) (lf 1810629) (lf 1810629)) (node (lf 16040943823) (lf 1098976173398622258) (lf 16040943823) (lf 16040943823))) (node (node (lf 1417349) (lf 13087637548) (lf 1417349) (lf 1417349)) (node (lf 855780147877691534) (lf 1008922871206674484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076883) (lf 945830694444744712) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130791) (lf 108864805060676) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237127) (lf 8855211853688846254096) (lf 1237127) (lf 1237127)) (node (lf 101717107859607) (lf 8265105231896812109908) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 120956211920916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056863)) (node (node (lf 778267) (lf 8265069172313467502620) (lf 778267) (lf 778267)) (node (lf 565315) (lf 990896932388569124) (lf 565315) (lf 565315)) (node (lf 876645) (lf 7231925408891845099558) (lf 876645) (lf 876645)) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 9150539918246993887276) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 120952655151192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17181843664) (lf 9002893914660080746552) (lf 17181843664) (lf 17181843664))) (node (node (lf 7600842263877932630150) (lf 12483584058) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369155862459154472) (lf 116560715481146) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 64327672045637) (lf 8117306064141126238228) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710125068344) (lf 120959433146436) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 87970997764232) (lf 123154966773776) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711622825) (lf 9150593984532266614870) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 6936777502612443775012) (lf 68725718605853) (lf 68725718605853)) (lf 2023647)) (node (node (lf 8191210140627507527822) (lf 9298275991627431346204) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5302181895) (lf 11409285162) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 120957419880486) (lf 1990851) (lf 1990851)) (lf 3359035))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 1135002771930906670) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174948559) (lf 16376389748) (lf 16174948559) (lf 16174948559)) (node (lf 66528306159669) (lf 12348915768) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5570207763) (lf 16643981379) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 136353669906516) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 101165002326036) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599003) (lf 134153707094086) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 9298167898639304491024) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 860277697908342792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 8117414159328276348964) (lf 15101305045) (lf 15101305045)) (lf 17249018081)) (node (node (lf 1368227) (lf 119858042454056) (lf 1368227) (lf 1368227)) (node (lf 5436399625) (lf 990896933999181884) (lf 5436399625) (lf 5436399625)) (node (lf 16040911047) (lf 936842188229836842) (lf 16040911047) (lf 16040911047)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 9298275998224501112872) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 107764958199876) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144620) (lf 107764085456946) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187979) (lf 89620667072540) (lf 1187979) (lf 1187979)) (node (lf 103915460059301) (lf 14227767348) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410819158163) (lf 103363220307976) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863572) (lf 945859281747066940) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10182981059645083369476) (lf 8043483056850111528976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593337364) (lf 8855392031758801862734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 8117504222524730900500) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719069) (lf 9003002015344788996178) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12684894365) (lf 1008892084880834588) (lf 12684894365) (lf 12684894365)) (node (lf 138551150198956) (lf 9932890132) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555800657) (lf 945846087607533604) (lf 53332555800657) (lf 53332555800657)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 116559775957036) (lf 1384489) (lf 1384489)) (node (lf 61028197556295) (lf 14966931530) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 134152364916786) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 1080958479508570156) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1135024762163740724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 74774039166984) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 936856480538820676) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 8855220860888101011472) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 8265123246295321624660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 134150351650836) (lf 121510733439131) (lf 121510733439131)) (lf 974959)) (node (node (lf 1319063) (lf 8043744272225569259548) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 14966620196) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 846767996659007526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 92919873962120) (lf 9150548925446248644652) (lf 92919873962120) (lf 92919873962120)) (node (lf 1712209) (lf 12818677848) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 936849883469054008) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10035389081661512728584) (lf 14228414548) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 63225878470707) (lf 131953878499386) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 7231871355800711905300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315284664) (lf 134153572876356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165808386184) (lf 7822347307946563190800) (lf 101165808386184) (lf 101165808386184)) (node (lf 94902964506261946789871642) (lf 9298276023513268551766) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 801730899531415588) (lf 68725718556701) (lf 68725718556701)) (lf 9445859000902036996286)) (node (node (lf 6509830161) (lf 11274715176) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 936846585403932722) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 828755797172748330) (lf 7852630117) (lf 7852630117)) (lf 3277117))) (node (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (node (lf 129204361715851) (lf 116559910174766) (lf 129204361715851) (lf 129204361715851)) (node (lf 132505178595473) (lf 666607517547266056) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867061) (lf 882808886963765308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 1008919577168183374) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 131955757547606) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 846758099712180244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250203) (lf 120959835799626) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 92369446043676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 12818907144) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218653) (lf 7305793448880598712356) (lf 139103322218653) (lf 139103322218653)) (lf 3318163)) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973254153) (lf 105015977803836) (lf 5973254153) (lf 5973254153)) (node (lf 15503777959) (lf 11409391658) (lf 15503777959) (lf 15503777959)) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 95669054717996) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832771275) (lf 936857580520210502) (lf 14832771275) (lf 14832771275)) (node (lf 1957999) (lf 111062620389426) (lf 1957999) (lf 1957999))) (node (node (lf 10537279621) (lf 92369915904040) (lf 10537279621) (lf 10537279621)) (node (lf 103365704237220) (lf 16107044916) (lf 103365704237220) (lf 103365704237220)) (node (lf 133605092909203) (lf 882780301003620360) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 12617187388) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 92368640737296) (lf 14295408787) (lf 14295408787)) (node (lf 31339772796967) (lf 9150548944137946316878) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 8117513229723985657876) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 1098999263142838360) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14832607389) (lf 113260167282716) (lf 14832607389) (lf 14832607389)) (node (lf 138551150084252) (lf 860280998322323492) (lf 138551150084252) (lf 138551150084252)) (node (lf 106390194929471084095471648) (lf 90167201955876) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 3825541159) (lf 131952938975276) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300615) (lf 13960208464) (lf 114912858300615) (lf 114912858300615)) (node (lf 8657969261) (lf 103366441533496) (lf 8657969261) (lf 8657969261))) (node (node (lf 9731956871) (lf 13087653934) (lf 9731956871) (lf 9731956871)) (node (lf 3154452497) (lf 102266795671606) (lf 3154452497) (lf 3154452497)) (node (lf 46734814781461) (lf 134149546344456) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 8117513256112264724548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659209) (lf 1008885487811067920) (lf 10134659209) (lf 10134659209)) (node (lf 1515577) (lf 9150593983432754987092) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 91270471270436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105583)) (node (node (lf 1269911) (lf 8265123215508996046876) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 860285396771553322) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 882796793678037030) (lf 1876163) (lf 1876163)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 9150593961442522431532) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 14967079004) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 8117513249515194957880) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715081) (lf 14631067738) (lf 10805715081) (lf 10805715081)) (node (lf 133602945163411) (lf 117661569302606) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785941) (lf 6936777493816350752788) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200461496) (lf 936857581392625734) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3959660571) (lf 8043735258429244735504) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 9150666044325327929434) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 7231952429390097743908) (lf 139103322218715) (lf 139103322218715)) (lf 8658067553)) (node (node (lf 1319057) (lf 1134999473396023336) (lf 1319057) (lf 1319057)) (node (lf 963883583311200390) (lf 14966734898) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564517) (lf 9002857878166480322602) (lf 7852564517) (lf 7852564517)) (lf 3195205))) (node (node (node (lf 756683911430455428) (lf 3408255) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 131953073193006) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353681) (lf 7674584199774221926408) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727329169461) (lf 891816086218522684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013756563) (lf 981901277938794580) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 131956025983066) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 9002857866071852417044) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 13959364688) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875818004) (lf 8855193845887406506012) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 68723570860077) (lf 860280997248581652) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353181) (lf 8117450188125295378468) (lf 16980353181) (lf 16980353181)) (lf 3408145)) (node (node (lf 88255274378863047984037892) (lf 8265096200508301541416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477229061658411016) (lf 909834883244310596) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 7315742795) (lf 7674674294856513683506) (lf 7315742795) (lf 7315742795)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (node (lf 127004935774343) (lf 954857684640104492) (lf 127004935774343) (lf 127004935774343)) (node (lf 1810635) (lf 13289119814) (lf 1810635) (lf 1810635)) (node (lf 16175194347) (lf 9002947954557074407474) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286289) (lf 13087604776) (lf 1286289) (lf 1286289)) (node (lf 96218744414351) (lf 1008919572671742004) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 111059801817096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 9003002003250161090620) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 94567664025616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 9298140911126400680014) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 990873288056700948) (lf 8120967257) (lf 8120967257)) (node (lf 1153060609204125884) (lf 14764834908) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270351) (lf 123155772080156) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 882810541331480612) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 134151425392676) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211559))) (node (node (node (lf 1351813) (lf 3309933) (lf 1351813) (lf 1351813)) (node (lf 31338833158153) (lf 8855364991469339918380) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 115455096979538) (lf 131405532717255) (lf 131405532717255)) (node (lf 17181843694) (lf 882806687940509752) (lf 17181843694) (lf 17181843694))) (node (node (lf 13892706443) (lf 119857706909748) (lf 13892706443) (lf 13892706443)) (node (lf 7583670313) (lf 123157516910646) (lf 7583670313) (lf 7583670313)) (node (lf 51133264076821) (lf 7231862348601457147924) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872528070710259515448) (lf 990899676335767620) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416458901) (lf 113259361976336) (lf 12416458901) (lf 12416458901)) (node (lf 66524279119913) (lf 8855419057754612645974) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057755) (lf 765702102512386084) (lf 68725987057755) (lf 68725987057755)) (lf 2056431)) (node (node (lf 1564823) (lf 8855446047466539712540) (lf 1564823) (lf 1564823)) (node (lf 1026937276495052932) (lf 909832139498405930) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 936839989206581286) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 9298276000423524368428) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223377) (lf 884831) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 1098979471933505592) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233928) (lf 16107462768) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1089971177395601554) (lf 117661971955796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206597) (lf 97866467393556) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 108858899628102) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 9150566924451595370512) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 9298240000213807661152) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 9002839860469435924516) (lf 121510733455517) (lf 121510733455517)) (lf 17249050873)) (node (node (lf 319523) (lf 9297996775047603634216) (lf 319523) (lf 319523)) (node (lf 5436399685) (lf 14966784056) (lf 5436399685) (lf 5436399685)) (node (lf 15369543845) (lf 108863060230186) (lf 15369543845) (lf 15369543845)) (lf 3227975))) (node (node (node (lf 1400971) (lf 1597475) (lf 1400971) (lf 1400971)) (node (lf 4094009387) (lf 8265123225404600696878) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020456222141603906) (lf 91268592222216) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 8117477222917199183932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 136354475212896) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 107762072190996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329235005) (lf 9003002014245277368400) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478164998020239958036) (lf 94568469331996) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 68723570810909) (lf 882786897200971796) (lf 68723570810909) (lf 68723570810909)) (node (lf 778331) (lf 7674737337554715590692) (lf 778331) (lf 778331)) (lf 3293461)) (node (node (lf 125905692598437) (lf 9150548923247225389096) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175256455500754599946) (lf 945863680263340100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 9002839868166017318962) (lf 16040943787) (lf 16040943787)) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p33845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf661d883d887ab0ec41ea43d787620f5a250c3b5094114162c485048a0f1624283459f8b0a167a29cc5870a7114d62c385348a67161c29945378b0e14da2cec5850b39166e2c2859a8b4316142d0504d87624132825c345209540261da90089feb07a47fa505b8bba3f027ebc1e51fad3df62c48f7c9f4b07ac7d24f8b87423e2a155c225045617a4155505981e2047a82bc5bd0d19203e417880e8f8721743e150558c4a18fa829c1d701bd41461128227001e16c4104504f80ae16fc11442a58e9e0a940e3504d80be17bc1ee45bf818202f4014401f8b7e007c114504b87421aac09483309e7b05a479e5049857a0afc4a45047a08e12ac26284c119f1411e82384b9096a33ea823cd15099a3ad2822c3b5093d410e1d180b91ee9410625c8eb6a07f05ac05a81c6a07b1d6c28d854b205640ee0e6883102f21e2e3e9878aa073056c370847d0a4d35de0eb81449ae71ba41b24cc3998635cc65f84b31aed16662be8598877f00ec1df50379d8234842648f12a06b188430f85caa0670e84094832ca06305740144fcb8afa1d6c7e5902f8d7a40b6414885b90ba216a815c57d039a152c2ca502995ca2bbc23e8af69f9f177c7e750279a063b142568ebca04b34ac76584b71e1d408e39a873d0e29127e330849ea0430ed41d784eca03f1d8438b501d99ee3a4c25b8e74893f03ec24f501b8ec23e9c80385ca86cf0e7c1b35019835a06dc0a247a78fa21e9a80bc1b50382051280ad001202707440db8198a02303c4250500fa00e402a806c7370e35402e029822aa013161c2c4849aa00f17b42f4874ea00b097c1b242d183c60b42801c4ad096e324a800c1d102893ffe15d8a789b230ed4078849e998f1ba41b34cc39b22330c2578cc69b23132425b8d90850b17e40f082851f353e9e3b08fa69ffb0ed424f4ffb83ae05327fcc12906650da61cf83689fef0e7c37483689feb180c04482769fe71d4c3378704855b0e8c156420b83ca17741054ff185523fbe31686290b953fb676083e31db93fae39e87330da93fa63aa87049fcf04ac2844fe5873e194c32b836a9fc706b40db81469fc30e7c329865706c909760f0807904b93f7e0f282951fa13f76347865509d13f6e2e883b88fb7208c3ed4fd9835a06dc0a64fd78bbe011c1044fd58bba1a327bfc0e7005e0c2c25c8f7f0efb1df4087477f90461dfa7e9c03f04093f4601f820a8f031f443c04fcf808e081a7e6c5bb0b7a1bd27a6c5ef1e993f2e28d85948893161423680bb08913f262be875d08c6165a7b0c5cf1ec11dee3da877a9f8f1b8c3af874e9f8b076c7d74fc380f2096a3dac8630f693f060f2804304113efe15c892a9af7175c2e98ed0829f35ec2e78d7c8297052c0d7814e8faf03ec251431d87360c723b9c7730fad3ef61d88059018a0f7216bc0291ea60b5c1984fbb807e081a7dcc02902ba071a3d4c8750f513ede2be859702ee3ed64138fb390d61e127d8c12b02991b8e37286e30b953ebe05c80de840f0794103422983ce08a27a6c1e71e993d762c580c51eb93eb6375848d0a6920b6417882c9f5700f407580289f531b840ad83509f4f187c3a74fa58cc203ec16f4fa38ca2172c35386909f3716bc7cd86129f43021c2e085bf0b7609e40b280288ee721943b946d78c4a190a369c6d70e6a1b4a7cfc83d0f293e762db85b107b13e6e41c886310653e6637d84cb0cf53e5e2fb860e9f2b07440a44f93815606040c581c69f230d6c0e34f8f8fb220f642a883c9f1b063c06b80aa9f171ad409a83309f1301f47c447e98fd2218c3ea4f8980f63e1e09e8137038d3e162ea8031099a0ee27c1c65f0de60b827c0c4b901ce04427bfc5d7061607ea7bec6b5026a14227bdc1cd035616543c6887510491df63cb88430ef93de62338f778c46190a7bac62505593dce37385348c2b01fc05545a38b0a168a308c6150b4e18427b8c13f0c8f04e40e346418c821cdc3234f6f8bee184a075c0ed01d6071a7b6c7b510c6213a7aec62f08913d061d182aa8e3f162c317844c8e3b1c74399871e800f07ac7a04001800e00047ae4f6b9eaa071a7b4c58b08913d9e7a881c68fdf177476747a18fde1e827b2c8630fd13d8e43187a0800b001400085f904b53d8637e86128fff04ac0e3476b8ed61ffa7afc5df1eb13d762fb84008f4b1fac42a87fc8edf1dbc3d247ef90c620e23d1c5df1d990a9e1d182a68edf1dbc3f7479f8f3e21943d1479d90c61e727adc3af077d3d660f2820a9eaf20ac3bcc8490ef13d56097813300513d4e098812d00513d46093812500513d3e37381630a693d3602f822a9e9703bc16f407180d601c401446958e761cdc13082aa8d1f1a542da868e93b32764561833913d9276619d833f13b13d260f3829f04e13d1e1b78ac69e8b3d1425384bb1c793d1671f84af1ca93d0e31c8e669e8303bc32b82de9e7f0744094814c9e773cec79f8df705e2394a79fc2fd05ca387a79dce031c660bac74641f783ba07da79ac1e70b7a0b541164f339e6a3ccc79d8d6d05ce382a79ec73b0e6609941b44f359e6a0bf417282f91aa53cee17583011a8d3ce647088871e6f0aec45b4f339e663cd679a82f1060e351279acd5f05da37fa799cd551be60bd471d4f318c723a82797c73b0e723cb602b805b038d3cae39c873302da14d2794c3410252052a793c03d023d) (ReplayFast.packedGroup 6 0x6f4199415582060c0c17b81a302aa00340258318a23b0b7416d80f71f59446e2438f7ca23317bc02f83daa22f097c82fc0c520bd445633586db1fd1054e0808152a227113c32046f18de2099c1b450e9873e43a2888c0370f1e00a2887ce9919de133473750858372037a27bc6e7210906ae3f381590dba06ac27b8526a21b04a40a4510b89ca3d6a884c5b30b861a42883c5b304e943ee13290faa20b202c41451039026209a880c7610dad43fe39f90a2a1fb088487dc2d30051434e0ab90d2a1f305740af8028a1a70de486950f780d200a287ac8130fe543ce0b08ff6a1e31cd439e871aa1df1d8431f50ed8d5a1d3a875c61d086543a637683670cb7196c3a750e78086082a872c0431eb1438e3788368a1c3097c85181b91fed42b61bc90aca1bf1d1415750dd8a9a436e3ab847ea1b3097c399873706d206e485150d78e7e0da286ac15721a71b7c1a950d18bb63d6a3ffc5890ffd3fe63b48ff8a19f1f9441550cd8232045401450cb891e00a2864c7f9106d431e4058500a18b121c7f3500f8eba403c7e450c38ec615ac83550c188ea190285fc2a7055a18a413b508b8dce422a85ec1bd028942ee23886d6a1231d8484850b99ea60cca85bc0b3086942d6379853882a7054c0bc50b38132023401450b18a260f0c857c6a302461402856c1570a9a42ae0e69076a15304a419850a788e21902838c61920e14296376816505b20daa851c25f1e8142867d2836aa13f3e9429a509d82da14da383c70710e31e2c438509b82b614a284cc1b1212f06f40a3509580a608a2849d00f08fd4246238856b0b35423e2b585a09ff307547fc508d82c614da845c4870a61422630c8432a10f1b742945085880e14da841cf9f0c2541e60e69078a10305b43798536a0ff02e47a0507d8072082283dc6890e2941e67e490779f6a05ea83ac0b920c141ce0a58129069141c60588432a0df3ed423f506d8c320f0c21a506b83b611cc2d0506987860fd2832c1d120c9419e3c78076a0cb11cc7fc506382b21b7423e8526a0c318947a0505f8c5e3d0282ec1d90b3d413e3f88434a07f0a547e9503988e6168a813c6dd0a4d406e0de814ca01f1c1c802c851104d3fe62b685a08f4f1e9c3c84ff1822e05227edc83310491e3e0278051038d1db63b6878e9f9706ac41b4fc38c46112a7dfc09300513ede01c82049f4f189415447cd8f9a20c27ccc7c706a13e4e07d866105c13e36007801b023d3dfe38285cf0e0d3dee0f3901a854b0e8c152487d807a3e4a16bc3a105ad21ee2be8f7a8557079c15548798a363f2a43bc3a11ff121d61d18ff090e7079c807486b839a3eda434c1e7209d2196823902690c7173c7cc485d8b0e40fa42ac57f20711b963728fa690930e8c802482f85863efa411c1dd1efd205e1d38fda8fa717ec7e14597806a3e320f9c1dd03e5096e0f0825a880b0eac202447f8afa165a18fc39b063d084e0ef821288030eac200431b87360c6a18cc39b06310a761ce829c83f307740fc41f583ba07d20fdc1dd03f50ee61d383b887970ea41e543ad875a11fa242c3ad090912061d684808a5315fc29444338b0610ca3c6c7d30f191f363e987cc8f8b1f4c3e241ab905e06aa402c82f10091e2641787888ff320bc3fc47e7905e205a3e8c82f0fcd00363e8800c8f671f443d9479b8fa21e6a3b6c8230ed920864118820908f212442347f790921fda3f2c8490fc9193e42e864e9007217440147bb90ba1eea405c85d10151f8e42e87e290a321ac434481390d6204a400c86b10011f2643587c88f7321ac3dc483390ea20ca3b8c8750ee1204643a8810900f21d440347f190ea1fc23e3c8750f8d1efe43a87be9087210c428481f9086207a3e7c8430f9d207642a881c8fd721543f547b190ca1ec22d7c8630b5d1fee43187fa8e6321f4398484d90ee1cc241bc87b0e6120d643c8730906721cc398464f909a193a2d7c8330b5d1e4641b85ae8f1f20d42d741ab8f1e06aa3c6c79103551dc63c681aa801b1dc4006476d8eda00323c2c1cd0afa165c413886b0f0a055c0bc88690dbe1c1441288750f8e0bdc1a8434f87320d3a1a8c39906a10d4e1cc83528a4f15fc29344ff8b0213fa280c5810a0110d62c1843487ff0eac1ff44038756100a1fec3ab07f9120e1d684828b2b15f42ca45918afa16422c9c57d0b2535ce1cf8d72877f0ebc1df4f738b0e3dca806c73f2019402e0f3900a9fcf16247f34cc7873e331a808c3b520213f460f28fd09fa707947e94fc9839e3f2212ec5fb04b91f5e33087d69f0b0e9c7c24f9d80aa3e727c1c1eb1f053ea61cc8fa89f5b161c7d64f7587463dd27a7c5651e9d1fbe2ef87ee85530e8c15442af87460aba104c1e5041108160f28204889b162c226427183d209c213ac1e904e909ce0f482728a63161c29844138766104a7a5c1eb1e95111e2c58446888b162c222444b8b16112a197c3a1065d0cce1d08332866b0e8419a449b876a126a1b5c39f06d50d961cf836486c70e7c1b1422b83ce08aa113c1e7044d08b60f3822c84ef07a413b4f4981063d2216dc1eb05b50b7e0f582de89470ed4251449d876a1272112c1e704490f6e1d883da8a1b1624286450b8b12142a284c5890a110cb61d0832c86630e841984695817a1a52171c1eb05c50b760f582dc85c307ac170427983d209e21eec3b107b9)) (q (ReplayFast.packedGroup 6 0xacc53b40cd8e9a2ed48ec81c307f2113439d863f1812307c5b78423186e18e421680cd12a941460f39050a4032ed490091f1175548065b791ff976a47641f18c1ea3fb19547fe51fb8df63dba8fcc1bf036605328fbc5c304f147d62fd87a704b947ce8f38bd4a3ab0e7c1d083a304e6475413851f1848a46728f7c2bb14dd47b62e1868ca3d7195407884dd1ff947a6123919ca36b0e848da51e7873e0e841d182dd05b616f48f2c01b0459478e1cf83a1182647145e551e180fe09e2301c39f07460226301808904f110062fd8400a3bf090c7e051dd89a6167a8edc7430376136426f8534a3b30e841d191d78bde017c11651d58b76006411651d380aa0f6a8e8c0790bf6100a8e7c7db077147361cf83a1239703ec33082e2a3770e7c1d191baa393011c2ef8f5aa38f065c38a51c58cae0b728e1c6fd1535470637b8692a37f011488551bd83263c9a8ddc07f04e146e60208f5aa36f00bc8db510b8bb6442a8dbc77d03f146d68d18348a36713948d8c0451eb546be2ed83bea35b192c33c51ab8e761d2436a51a98caa40428d3c1bf036605228d2c73b0e921b3a8d1c73b0e921b328d0c039233f1774104519d87420e8c8c1c05304493f0e235918288df11bc7e1519b87321b7c419519983d2079c154495b92b6117c228895092b7256c22a8b12a32f125c28651958eca18fa32dc65f0cb5464e34f82cd06760c6a8c8cce51ca60c2c6ac48e7805216fc47341f3805e07ca8c7c76903b611dc2d0518d8d021a247f7518b9e820ab413182190b9546260ec812b0b3e1cd428551878d3a145c35e518583b611dc8c1c7690b4545f62b989950ae245f28c0c1b70a7143ae05990eaa2ff04ac0a3517d95a60dfc543513b8e6a1d1431f51158a7e1b743ab81cd21ba0dfc88a480d839e02c489d85988e4b02c440688070fee209421a872522c545ee0b686f30a6944763ab911ca2f31d9c3685177816a02dc01451758ece459a8b9c15f02ba43de03790f6a11f07643b1908ea2e3055c36f8350a2df0e1c7fb516d8ad61d8c1c3871aa2d71acc19a51698eae14fc23f516783aa167a8b2c76706313cbe39b8f2f0559458e0e7845f0b3143561c0825721a945862a6817aa2bf15344fd515da00a1c22383c3790e0d456e645823d1ab51cbe414882b10b6211c362872f0c753eae03f81e91f552ce62a38545167141de0e681590a8241dc2ca47cb839a1f2a8acce670d763c924c1c69d22aa2184416880f0b32067427f49819302294c2a08982930314fc2a68980969f147c2898b410a7e2d3a8abc1350a19424e36e9092a2ab1a7436040f581f203d40e35153873e05840e3515182c20da28a7c7330c85453608d8146a29718bc062844a8c0f048c3035149a2623cca879c38921e5426e370909aa28f058466347cb82ae1b842a087cb06a5451606082210559450e08b811d0051450601a80aaa27f121c2845135a26a059c16d4f2b8c5e3caa89ec2a7037a0cd289acfa5227a0b720a9c153226a2c0a89ec65f0a6904b6096832ca26b252c0549134a27710cc89cc7f7105544de19686af05c144d61608a38a2670b347d4513181de0b6a891c1350a15447e095850aa23b165488ad0050e091f163e2873094fb02c40578a7ca1271d5c8494fbf8b7e0ab2206c40d090e1cf429a4fad876a0ecc2994f2b818a0ab234ac127024a02947df46078d460c72206c4870a6614242068f54893f3d747fa905e82a7268c4a581530dee2a640e58b0311d2239457f85850c0e1a3c573854f0cee041c34a8af90aaa44c462d8e9f072e0e4416182bb0de605b44f68a790eea14d412f80f106d6444424f8fa506823ec234ac1590dba4452303c5672266119456e86950c0e167a3bac40d02d614da303c7330a8e2be430c844f0dee2a6415d82c11f5a29e451c8ac30eea2b441c8911d0c0e0b3470283ef084638023bac73302da3cac12f90a08c0f2b0c2a38af90162072c54c8ad10dbe0b343038775019d3fc67f8814d029604747a84ff180da01cc7a88ff100513eb639b87330e6a0b0c15d82c113da29e451c821505520ab412f81b9037a14d47d68335091e0b8234ac5851532167c39d87370e661cd447288e905860aec16089ed14f228e434a911f06822b0c8918ad104be428c15481b9037a091c1b5814701de04742df511f91ca23a488f8ac322462b4412f90a3037206f41b5814d029203bc88851338ace1672895c407225544c633b81071a55431e86387f4a25f048c3518fcaa25b059c0e3512b8e661cdc894c537224f06e47b451258cee041c68951238dbe055c0e582cd06a21f2e3e5878902f54486438817aa22b05e44388fe88e0f055c36f870702f53dfe2aa859e8633159c2cf41539346252c7bf8b031ffe0b0451c8a990a9a3f244138fb308c6073412f831920be2b9c56e80b10c32054c561911505860d044f6511582aa0b0c4f6509f807a1852807c03d01553dfe3ab8a9912962c0c56889a308c61e162a6878491cf09847a048e38fce1f2a350c1b90a6d181e3e387f106a210cc0a883f90a6d0c66083817e82ab085415482a70e8a0c620a9c8e311ce1d5c54c854d0f0a2b440e690dd104e214488a8fb302a620ac3bc88290f8620942be83150736427c8078fe91efe20cc30386a102fe05ec06781550f21427e36c86dd15f205b42ad909f06d5447e10a82ad0633) (ReplayFast.packedGroup 6 0x1b868c986e10f892cfe2c2858915d929362c2858915da1d0439c85890b0e2e745268b3f172e30ec2128c6118ae0a2429e853f175e2ca45a6907b1fa12e765ce82bf056a1d2c0e2858913ca29c4156824318c20a245d74b9d8b1228c25cdc19d0b312e661608a30968b16142c4858b1626114c5a24b9788ba16242c5845116292e4e2c4858717252e5632a9008972703c424e4b89876a1f5a4d6c05507ad1c263ab87088adf1d8c2b79166935326b429f89a8970b1bcc0b6836896fb17dc5bdc5d11f3d2de62388ff896ef079c0f2824c96cf40b43604a8989b20efa541c7650da9299e1a0833294cb1d9436688238e8a18f23e7c6e70a611ed61aa82e08f230c84115477d86420b7a301c6b522ad17ce01981fa874f09940b48362859f1e643ed8259806617641dc421184b208440888483059e176401984a5074d0b3e5c682f317a90966108811109062f2c5be82f3005e09645bc85d3181d09665e58b7d01ca0bcc01784a50ef90846088821104b20b3c60045e3873e0e32167c48317962df417983a3059e29941c18bbb05360332167cb7d098a12fc60982cf180909661088111090609621d3c0cd0bc62ed212cc259074e13245c643a784b20e9c62984cd09860b3c62843a797120b3c5ca84c1170909661c1825916ee0e0c5db82f3151d0e0e14991ba84b309645c98bd90bb200cc17985e304fa07ea12ccb8d0506176401983a717aa0bcc0fd82590f250b3e1cf81970e260e42108c111090608445e48be116f600cc2ec82f316f21e643ed8bef102e2fbc01985d917922dec1798b790f2a20f425b84cd17ca2fc432a82cf1772180c8dd8bab17c609ec2d991c11edd0b3e5bd8bef006617645e482f316f21e4c7b180cd03be0a0c1c18be305361f4a12cc0cd03be0e7c1d083a315062a2453282cf04b10e0e264841f17cd0c5e072810884230444241831716fa120c5e582ed019a0e7c1d1821116ce2eea108c0e5005e0bb43018bab17ea303c2f985b30b860eac2e98b790f261e6c3da82110dee0e0a108c0cd03be0e8c3498c130c961bf43c882d10422299a1c1c02f05da174c1468b790f2e1e543e7883d07062eec4118baa87070d341c14b79976a03325bac5e303f50c5e1cf8317172e2de41768a89069a2dd25cbc305151d0c5e18b8b7909862f425c1c5f90c250c5e176831716ea133426484c30bb200cc5cb8c4f051a07ec3ca883d0bee2e0a5cbcb970c06309a5cbcbc3083e2efa5c1cbc10c261bdc5d585b30b861a4c6314b758bb200cc5bb91bb175609ec5c985f30b66170c0fd8795107a3d8430991c117290c5e17680cd073e0e8c5b3411189062e645cf8b83062e2dd408884c3174904465ce82ef173e03341cf83a302222e5c5b3c34d174504465ce82ef01ca044218bc483173e0c5c5b38b9a97470a6c5304111a37609ec5d58bb10be617440884b8389062e7c1cf8b83071a06445d38b7497070c5c5cd8b8316ce2dd40188ba317652d9e5d2814107de2d9a5d3cb83174e20fc1cf8bb323760e3c5cb86f7176217442fc82810c252ece41f839f04f60a4c5d88b970ba217e405483910dee184a5d3c03117471f6c40b8bb09707307c5d184a5073e2e0c5d3819707221c4c5d984cd16ea03c47934c1f89522e925c1c4bb1749208e2f98612862f2e644118b751706033418b839f07420e8c1728b9d03220e341498b97053629a25c1c0cd062e0e84540482381fe0cdc8d3448389062e0c4118c1e822300c41cf83b90fba1f643c0883d0222184c0b98379174e45f45634c1f973e0e7c1d083a305b644c416e802116ea170c32b827917662e5c60f8f8107220e3c0cb8c5d174e1bec5d84f8197662e7c5ba8743073e1cec37b8c5d18d3471c1c64c5d84f62ec42fc8bfd97fa20fc3094c1f873e170c1d18279172e2ecc5ba80cd173a0c2414d8c5c9047208c60f8c6298bb0e8c5314c1f983e2e341cf83a105ba16d462e88231fbe1d0c39d871717d20c248e14c37852246ea3cec79d04252e0e5c185d50b9e303a5c1c39f074230dc2e891c518d1120e16584830bb2175c8f14483983e120c0668b83239e08c418580331f01473e4118c62a39b17e43074f9f87723e3c3074b83873e0e8416e91cd1706208c5ca84b50b862eac5bb8033019a08c413e8bf89f0307e43cc8bfd8fb63e125fcc5e303ed208e1cf83a12389120e60f8b7d005e47345fe82cb019a08c4411827b03ee1e5441e848317760a4c5d58be1181e17cc18286130e0230140668231084a0ea431c8bf889070334118802f059647345fe882304f607dc3cb88430f321dfc3c987fb1ec6039c0ef829b0fa62fd461b830b097219247c0867b0906151c20f8c04986f0b2c8f14823a3762eec13e882323c5307e1cf83a12261096610882590b5d2ed611881f897570e7c1d191e08bc7473c3cc43a983ea07767cf860e819b47c462e8bab019a174c8f98bb5186e467411781f50f2a20f430986f707420e8c029822d0bc607748ec8c1f07521e4c2d785bd0b6247a439d874923ce2f543258c630daa1a328f9cbb5186e47a45ed80cd05ce47ca8f8cbb5019a09ec13e91fe986f2dbc8f88bb523b2307c5b7842307ce30da8ffd1d5178947c68ff8c08985708f40fb4bab8bf217dc5e286031855033662e9201176a070c0d98bab23e2033406f8423181103365da91f11812033420e8c2aa407))) (q (q (ReplayFast.packedGroup 6 0x158427b517d83b23ec23e9c1e10fa52fb62328bec9e9f13748d4446f817611ba2c3c5871e9d456e6f2829b1b79455e143827d1ba5453646388eb06f22242896c89b05622292891c1eb03d2442e1c79017872e05841b550098bbe3f7a7fcc5d909922dd27e5d15b047631ea7cfd0bf04e106560ca811e9f0303ac08f4e1f806e442a630c6b52245157e2af8c60863b1a7c18e4c6780fe01ec7a04c6388fe44e421a4c61890e315a62ec75f0da9315e0b18534964307448a6496380ba0f5a4a9c95512a611542308b2092a725544a9845312c5314e2fe841292ab117c22e845112a931462f383d8989f1d343a285890266142c626c059038d309e10d8332984709048ad4c1f9846307c64a4c23984e308c7584c2787da309a622cee707be3c0a61dcc3b05e60c2c70f4c3b9a260bd466d4c2f985e38bc1858cde985f0bd41798d2e984f0f8c76a4c2387ce3a9a60fcca307be326a609d0071e5a08aa607c65b05c1162e2c580bb038d30362a08594977314545dc4c05903a1ff2600c2cd061d2fe6322824f0c4208b25fac6270b952fb62aa8407225616840d681b10a6e2f9639f8f6897c7025c0458f5097c302c422d861908692dd60198b7497bf01fc13b4bd98e6e1cfc38a4bd78ebe1b325e8c15706e21d6c0e685410b2a20a4412882710b61f1c7d986c71f520bdc0bc4bcb8b0e44b25e1cf5102892f060ac8bba977f07340bc4bbb839a05ea5dcc75b22a92ede32582d0976b19542514bb390b61b025d8c6570ef926ae32b868c935326a44d54baf900e215a5d3c5dd174d2eae2ee803f174f090c1044ba58eb641da5d1c24500ed26c62a389b0973f16d41044b9d87121c625cbc0ef023d2e562288ab283f707ec3bfc7990efe04225c9c191201d2e4607384ad021d2dce503845113e52d9612291a0969b006c16f4b4581fe051a59fc2431fad2cb63428396955700bc08749c5848e402a4c5c07f04e9218e0c88f2690a70c8416e484f85be0daa3ebc7d713891fa61178fd68faf2d642a08b5e8f6b144c5a047478cae1d0607782e08e73092483e45f38bb217ca2d7c5dd086113d632b87b4886300e47ac41e3a05a1b120e2c7e9102d070614a895a836b06d4606898b189906d621381b503c631145968c6718c210c461787410e72161c62b87150962148c37d8b34836b078c6228b2d18ce31842188c2f038a1d0439c85850e8e161c62686cd036a138462b87150a461bec5ad851516a906d60f18c45038a07040da8c4d028e13d45948c22879317dc29183fc83c731845968c670b9e0ebc2188c2f0bee0eac0e281c10b1206d42c387d715562f5c5c881e30c96039417b8b3f094a134c62b814710c62ca4427885318463d942d7877f079200040874b3f8b12161c24e9009002616d47ad4b2d965a311426c8b94965b31342ed81c5038206d427a8c23165246cc0a34b298b12162c4d6498b93160f846114ad78b7a0b7a555c4db172510c62c485870b1610c46228aab172203c425185c30102104a555c5890b0e0ecc2188c450fae2f5c072858b0102318420f841d0826315c60685b30992174401883b90fba1e04085810f02e60bcc5f68fdf175d29361b583908dc30d1c36a44f98cae0b82218c1c50dc23132217c4fb09f210c42178fca936b0064055498b8b12162c1f783d700aa2dca370c4f50dc1256e2ee8fd092b30d541c746e1984616242c3858b07aa0f5c2dd8019082518361aa838c880700cc5fc41c5838a1d2c39c84251651071637081c517be1d0439c85850b12161c62b89b51722100c59e860d1362151c0b98b4917da41ec7ef8aad05fe2eba306c5890b0e16142018b3d11fe1b844da8b9118ae12940b8809f12b630ec211841918c2303461780310ba20ee429187dd188a1e043eb810b01ca2f5a201c6e1136a2e4462b895902e21b8425285850b16027c4ad8c3b08f2108c20c863318c2303461780310ba20ee42fb87d50fba1f647b28781107a042c306800b0a7e100a4acc6e1038a26d480b8b9118ae25645ef81c10e8e262c17d830305fe0ba45f68c67175e2f5c344868120fa00e41058245070e0ccc16e49b598ae16242c3811b167e25644da8c670d0a313452685410a3e2d02526c51f136526d63a08739135f199438a498b8b12161c55585411315256656b85890b0e26d2370c1c50e961ce42c285890b0e29345a28c570dc22cf44ac8b93188a148c2578c2f181a105459449599722405c26584c918ce46bc60646e198ae1d0439c85890b0e162c5a6853d0a962cb458889af013e256422c8c3b0846303438d86e103222e425a2cb45181a29343708b91172631142548c4c968b1d2c39c8421165330ec31e8b971689293652685870b122c942c28b270e821ce462b8b4d165a2ca46178523188a402432a8714965310642c48585164e162c5b28b08949b16242c28b270b162c245268b2908ae109461d4b6588a230ea5a6c5890b0e14fc2a48b24965b16242c38b2d0a7a2d0a4dacb430a8226d256bc5890b0e14fc2a689ae838b29340e2495b8b0a162c2c4895a949b1d2c39c863e8f8b1b1c81685908dc3133425b8c67172a31120e2c589149a2bbc2c48b65038a1b8405089428dc30b0c4f241c5967e1d743a581c50b1215ec2c3858b068e0d0405087c5057629c456b8aeb15e22a4455e82ad2146186434f820d0dc22b223e2c5891285) (ReplayFast.packedGroup 6 0x176c2da9218a43b10e402f83d89f2328946ce8c7b247a487405c862f0b621d343a58d7907c6360c1ea83d900be04ac00c921303ae3e4252ec35b217d289691f8d9d0c7236248f38d83144a176c52e8d78944b17846cf8421077628945ec8a3aa47f47d452d824f042e18bc50e8c5118f6360c1f18d790bb60eec6cf923f24a719cc51747e18d3a145c3f0525180ea47d2921cc791aea0f8c6c047e1878641a428088070fc148ee51683c31461433e8678598a47311cc7e2521583b616cc2d88fc5247540e63ac921490bf076c81c47e58fca217a916c35b010e42fa100c201146d45660eb80df17c648e231bc7370e8a1b32100c63722b218e42ee85df00e208049218fd3143a16cc2d8874d0e8a48b4925809f14ce04a4854838d03ae08541ab858b0c6148b62d985b11c86394406c922d191618c421c924f87c63922921c5dd0e8a1cdc3678a38a45b16d406c921904a108062ee87450e6e1b3c2da873f14b628e41008a1d245a493c9218e68a49f296c533924aa45b48b452d524b867628a2921c6730cde28bc8368a3a8c6f01c48ac8fd3049218dc31c85dd2486492c19b85b30b620d040eb8a290d3e2f8c04f863112fe02ec06f846d146a49360e69222a49701c47e982430492080492551678ada459a925d1f50e7e0d042db85b5248a49240a38f4b0322403c1c6861500fa0daa924c1bd1ea2491e03f82a6a48b06c40c78615054d490e91f8fd2a4830f0c280523f868e28e291ec9c90572285a918c69f0d8148be2b58714a45302c40675159a45217748ac4f919f2242fa5f1c5b70e7e1d2c39b80b9246248bc5f152299fa61774792873f0e6e0d1c914523b81be48e605d8630a46f48c491ac631246702ec82952318172414a90cc73f0e6e085490c922f884a1c52916c73f0e6e47d410a82a124321c540cb80ab071a213e010807d109d4866150873f0e961cdc3a2838f072e05840c792190549287e50f8a490cde291a915c021015548a650e8a390cde19cc51d8a2f244f15c438a4be3871e0e5c0c78be322a548961a38fd2a43348141b551f5942e0aec48f51a7813e0e5a512ca1d0cee28ba038c071144a469c1458d6905020a2c39b85b30e7e1d142ee87170d9e3a8c6e9807f04ea0a84908828b0c720b0430591f51d12253406c8250a34f01c48d39219146d488e28f921f83c6166290ccd690e6e289439f8d5b243228ec38b871b0d061a2451c8a1d05ca0bec19f8d5119922724077825300e615dc08f521b8e6e1d1436a51b3842a299a8d3c7370e7e177438b8a37147617748d386392365469e51d85dd0c72469a512ca250bba35a41458a37144a177431c8d89084a289490d85dd1ad20a2c39f87370e3628ea90cc7012432366a90dc5dd1ad21c046cd85dd243318e42128d8894bb0f846ca4a258e7e1cdc38b8a2524320a2c90f921b14b9487e512921ea4431a7c362521f8bc2487631c84231b11486e37e8d9ea43328946b45217857a27aa8fac60b057e27ba51fc459147d296e48f82c31391289639f87370e2e177c7e98249144a0a2c7518e73191e296c582828b0df63a6c21291c787da3a2252dc28b0b660a046e98bdf0e7e18e4160860b1d122534212809f08e6106474d89a51602150484e8afa944b1cfc39b8717144a28dc52d86fd1475296e52d8a3aa0f740b42cc4a5b8c723c0c5128701084a3c82512cea31fa641ec52e8a250cde0d1c52d507b8bbe39cc7e98249191e00b475186391d12469c2128e9b0832131c74088171f1e41ea6e5cdcb047232da8d9c7010dfa3c842128f02a34f3a8c74486fb084a3a6a038cea1238e46cc39b873f0e2e16dc3a6874b1e4a399c17e91a7143a47d454d827f05820ad41bb83811bde24c49078a87131201fc15081d30546058412881c706ce03cc03851a79cce1cdc39f871722b209fc6f791cf1b9208dc8d351598e8a1cdc3678a3922b23c628e3c5dd1b3946ce75091c72365485634f863b0d8a216c422521381720a9a8e3c73f0e6e1c5c79291c723ea0b049098a9b129a0dec04f89a4a4270e041be8989013e24c28e3c5b51476287418482f10cde34b47168a3906863d2a8d9c73f0e6e1c5c75091b323ea0afc8d351b39d4246cc6ce48479056211c31d51b3939246cc6e482391f6e32d28d9d1cf238e37bc8d98a2b069a38b2908cb05160619bc54b520f94c60df453d520d9606482e15a8a78a4132874903ca2b06e628ea52fc6770ce6297a902c0f305bd480602a83d8a38f16d42d9873f239e471c1b4832123ff03dc16f51f5960a0df454b51f38c5e31428f8c4690c6147a621c8c50a3cf10e47ce51cf8b6616c48e751a7a34e27bc1c0896ea3c7010c1024bb781ca2eda8ecc321169a1e428e7c2a10452006413a51c78e7e0d941b382a12387021c13a51c1883a307a8d9c5b50b620c843c8801b05c546a60ae80fca34f027c4f58917058227221d4c5d307510eae1d591f491cf4664473518b9fde462a4c1c5151305453e39f914ea1fb07ac87e42d78b8e0b5a849c53f21251c9622a8724901b11644065161839a45823c2c3730f0921ce8ce8872981b07346064b758bb22dd25e0c541178141ee2e88f6e9673150459c4f2f81823cba836c57120f5418e229906c984f151483141318262309a533c12914cd2a262ed8a88a32f1ab48cb517186f245c28b6c6e922d943760e690dc89ef)) (q (ReplayFast.packedGroup 6 0x36ea5b9c5b1239e48746428ddd07c637823e2cd970c5e09f414482871baa473c6d782310f8a281c4bb8b730e7e1cdc38d8e9d0a9a28325b9c42516e63a2a3e2d26b13d225bc74584250e7e1cdc38d8e9d0a9a27ba1cad27718e10a968378bc083a70e5429b417f946e05fc52d90c314b601c44e4823b054a05fc91e862f145a114c51d809f12fe0e5c23990491c6505fe03889c914b628dc91e8a350f8a0db48d3927f017216dc2d8874d0e96074c0458097030e0e240e3927b02fd1f1691e862f145a115c118823b0f8a28ec04f8dab12fd0a9652d925b054949f604f8a5a854b01c44e4823b14b649f451b923d146a1f141b682a524ff25fc0e6923d0c5e28b422b875d017216dc3a6873f0e961cdc047809b20da28bc2a5847f104e075c7a88fb3038e05445dd47c5a47a18bc51684570eba1cfc39b87170e36199434486830a7628bc51c851b0f8949f603889c914b628dc1188a351476027c4bf8397247a18bc51684571b5736ac824c37f143936ae86e88271f6620943f8873f0c2e45845e081a502a2055c519843314562e141fc91cf0a6e10946d5417fa09242fa0bec17d033605fa924c02f03ed0a9605c85b70b621d343a581d3030e025c1529249038d49ee3a6874b1ea6454c0e390bf02ba088401452798782142a93bc2f31911498e0ab903d820e40f2193c30b24c50a9639f874b0e6e1d1419382a49f6b153486e8fb502fd498e2668b7494b7297452d8a36a4332c1457e8a9713422b3c90ac7570f0947ce26b91bca14341347de82a697c70f6406082a6840349bc02f91f281af24ec19d893080e32f8c90c807500e2080406b921917c6428490a52458582250290ad203242a09328acc2c11295428603a85df0bba091490190a1006a4914317873724cd42868ac862f0b661cfc3a29277037a0a8c05e83332282498c0cb841317b2315c850838ea4ef1d343a59159006a49143c7862f0b6e16cc39f82a700fe18549318029032e104c07a8534a4eb08dc69b5273a2b23d9a938c91d1232498622b891aa433035c100807124322f8a901d20305820ad449552198e8a1cdc12985dd0d9e09442da85b30b6249c490c863124c211a490152618b6616c431882c1056a11a493052718e8a1cdc12985dd0d9e177c12885b30b6248dc9384f439e863942938cc1f00be3144317920305820ad4930526b93c2115c4f4526995fa26845d28af6a093016c1154be3840229746cb80b900e216dc3a6874b207e075c9359159038e026c924443d93da0afc58140d797c6035c03a8be300e241243a6874b0e6e00d40a1813b24ce10f40e391e780fa479a933c479084a167a824cbe301ae01c48248200a4c745040cb8428a42f3e4c19a5049848e48b47c8920322b218bc916874d0e961cdc01a92450276071c2d182a312a634f206bcbe301ae03641008a5da42e4124160891681af498c0388be30402365c05c862f245a16cc06b8a5d239e014c9338c511a7e0f946c1526397c648b47c89217040148b61248fb69ae31d6c9114c73a45a35c41f883eb18e535c66b883ef18ed48b663c8d8707da35d26cbd263056a0afc4e54be397c608046cb85b3245a262c6a0526582da0daa6cbc20124ca498c6cb80b917c6080403885b70e9a1d2c935915924d2075c0e380412491498e93189eaa4df017c114526d95b6114457e52659b2e2f8c100926500e10c9e02d8326a4cb0afc15a89cb24d64994934c5b11ade075c3cf526588463e4269acc79047234d26cbcbe324ca080269fcd97050234fa932d26924c949ae8e78d40a4d30afc15a82c1122e48b449547b98f721f02923c0bd248d499e69e82a1131534f66c582811a7949969019217245b093c90ac2a11a8336741408d40a41719bc5b38598a2cf2bf456d8b03039e02c422c875b086a44e42cc5159837248b4153415382a62d8a1cac16d02c60e52827c35705c12f8e5f180710bba1cdc90a9167072d2f8e8ac80710402177c9058fd3209e16cc2d891f10bbe3f4c5f1904ea2b301c410085df0bba482c7e9904f0b6616c48ac47878f761e1a827d04f08f218bc901d2031291413e1a389490c2e0acc5818afd14ee1d6c28f8c1f08be18bc8b183c115b62094058904ea4c70ac453b5217a42e412448e525f8ab6121c273525da4be3442917c2cd0639485639f8737245d1e7e317879ea417489403882011fa60ad416085dd066e16cc2d8873f0e6e49845f186312416298c3ac925d14f61c5429d921514ea147c22e85911052216c1a086c50d3e29a290ac46d24292f8e2ee8be2a4c31cfc39b89311256252c317893f24ba114c4a687150ad6251c23c851f1ded497e31c8d2ca4bb182c3378f24a4b71cdc42f49b5801e26d2100c201146d495e21180de944b36341758d4a840308045129256a4b3492c51c5257a4ae09341298d5b0e6e1d149288a1d042a49569259254a4af356c39b87451392287419f92558daa28e2921c35517bd34c617b8d30a3cf061c055479f98a20f5400c80c1189e42fc1ad82a684271e7c1094a5d8e9a1d2c909813b038e021c52e921297332e644914327864e08aa7c8cd9d0c7236226b7d2431ade31cc1f08c749adf0fa41f78d6e944b01c41008a251f2201d43a2923d0c5e367431c8d8923ce360c91d923f8276142a7c8ca250b6616c46ce86391b1231ec7c8824f243a360c1f18d7923e2) (q (ReplayFast.packedGroup 6 0x24344a2894318ae11ec4c146db8cde1d6c95343c5839a24321d5c0710c4a4a1c2af911300e21d6c35c86230b6a16c439f87370c2e1d141d5864120da0f1419b9259145a247c53390a9039e147c90e880d0b320fe441287f1216e0f0c51886031f2603ec250816d0c9f158429b43c587561cfc39b80710c4641b42e6875b0c2e1d14516891f114628bc05981cf0a3e19cc3f743ab8eb61ae403886230b9a185c3a28b67066e4964516891f1476228c53390a9026202cc0e7866f0a3e08341658c51101a166441488250f521fc414e90b7078a0f0c518860308f63e4c1a583ab0db61a643274b6780e2188c2e6875b0c2e1d14516891f1476228c05981cf0cde147c3f7c80d0b3220a4412885b0f521fc43608bb9216e1a7c34c869b14620f0451486030682299c8548f93041a0d2c1d5829c8abf01c48608fed0eb601c431186250e7e1cdc30b92872226157c836851f14da24ac53780b122c619cc414882510b61fc421a87ef1b7d157e3ad873f0c2e1d145b3855f067629b44958a690162147c8b18131104a31443f8843507863184538455f8eb624ac956920f14f619bc28f916310524a8c42d85490a7e2ee4537855f14e52d9e3ad8337068224ac53d8a690cde147c8b1869f16cd4ab63ad920f14f62614337851f22c615349514fed80e2189450b4f9990b63fb2436c86d10b61afa0cdc86703363e62955c69f24420b349118857033a1efc18e52a9a18201c24fdc6730cde27ea926c75b24994a9e9518590a54b114449052a39052209c42d88510d821ca47f950aba156164a91ec50b247a1412950c08304e94a7e4c58d3e9bdb14e40db850c9b170a246c54d3f9bda34fa94ec0b3218f048c8634bb38d3e2eca94dc6dd02b24a66382887102f14a5e53c866d14dd379e33b8a989b17379c13e8d8a93a319bc33689d097f3037c05b8bf88abf157c53850c787861a8c8634ded84fa0a246f6529584ba0a7263fc23118fd4a4e90e9201049d31166228ecea52336241188dbc9a6f08e411e8d36a51f15342a4853f121a25042af894494071cdc3a28a028acb159484647ef80c60f8c36387ef251b0cdc129528b8eb61662944d285250e0ac648f82b112554a1e48b9285a50a0af415b8a16a50b272415989caa50704d419a528186fe3ed28aec75b0cde457293fc12309fd45762a690dd06fe457293bc45d0a3e40e2923d247217d47c629b91f0a07740ec23f504988c6115c4904c2f985e412493b8d9e987730ec6c68cc105ee352a93dc055088d49de17b830b1aa149ce22e8846991331ec17a8c88a4d715542cd5267835a14d2863d0c708693aa622987590a2e18ec7549068a4ab159c51751f5a40647d291ec12f0941286622e8a190c5e114c51e5237801e0f6291ac5370a62059c7fe52339b1208f465151f1a0223f9a8e7c75d0b3147063ae8590a09330bc6644fed8ce61b026dbc5690b3d36ae0d48434995f3fb465642a3a40647d451b417f9b2e48f451b40718b7205fc15180750b7201c40bf8caf1b6e4122423c51f108d32966d58ca4a0df114c56c48478eba211c2cc4caf8b720a8c0bf8075195d413e07b81c687ef1f941fb4f578e021bf47324caf9eae113c2dc8cae978716e42db8bc2a09316cc7ab85b10b7247c41514f578b723d5c151503185361f4a7b3c16d02ca1282657c07102fe32bc1514f578b6616c491b4caf8b6616c465782990c623b4e2349232995f07b4127822f0b6616c465791f1083216c490e85cd05423d5c01581f70f263d8c7698ddf07c6108c6ed4ed38fa63b4c1f184231d553d5e6418c9f0fa63d8c3c981f70066108c64a4caf8b6616c491a85cd195d3b7e09a83329daf11744924eb3806607e23cec79d0f253aa63e8884a9d3b147433686c69bbb28b46ee8a309bc3117c3ad8dbe9bbb0f0c5f04caf8c5e0a6411781ed049e328c15082170056379462881f70f263d8c3e991c11dd5325e39f873707121c6a307c5f90c1e001641c88411ec61e6c00281f685471cdc64b92030c5e32bc2db807102fe325c6f09203050e0a2413e806d1bba18bc39b82a312a638b60ec85a29bc3480c6dbc27d051207b46db42a3806a1d343a58e8b1bce01fc15185971ecd36de12782a11bdd36ae75983e31dad325e51b8c9702fe1cdc3a291f50c5e36ac8d98caf1b6d377601a807d206245026dfc1cf0a3e16646ddcf57019d36de39b87451e86495450e4daba3ea18bc39b8dab0286499a6d5d1f50c5e32743a2834700da04ec51c8c510a162e6428b8ef6992f325c51b4caf995e11e264bcc9723ea18bc23c8737195f07649334c9782fe01c40f6824f23ea18bc64b8c9d88c2114c4904c978c5e085c6518ef718a232161f48ed499031efc18f4bcb9a420bcc7124b7381ee413a501c6870d9927763a2911e8f8b38b41798d2c82ff296c92d817e8f3f1e7c6578c9d07c2325a3cfc79f1d520fa4761479f87c60fbc76f417f82fe365c0388a5b24fa1f143cf89dd03de2a5a4eec07114b605fc6cb927d0f8a1e7c13e8289050e25dc0eb8a07017216dc3a6874b011e026c939809b011e16dc3a6873f0e961cdc5b9887300a63d4c01481c71796059450187cb13b92dce06f842316e51e7e317827d05120afc93581d7017216dc3a6874b011e026c3cf820d24e51e7e3cf80d91bce473c6df479f817216c406f842316e632043cf8db707c6) (ReplayFast.packedGroup 6 0x216c3615227867e272263ec23d18f9078e0f18a36a38716f42e1863090e305e44388ff2a38315dc5ec4c9786da0dc464b8a2aa0cb0e3c9038e3a992f0b541b291c306cd22c6340873f0e6e489a454c1bd01bd1eb62a792988dc31d4c92a41e3858a1cdc3a2863302fe1b8439b88a903c622c439b88a903c641948618a2f14722874339897f14760e5c347837f1d45078e162863302fe1cdc3a286e1143a0b14319817f24a201c492982c50c6605fc92888a903ae28d451c923103c6046c8e0845d0eba0cdc1a08a290d3e1eb451d85750d8a488c42b819d192e1efc9178a2a8f5b19bc3d651c18a2a45fc51847ad8eba4a8c430882d0f5a47020f1ca1d058a28d44bf81cd08ba28e495991cf10521d7445481d70c6605fc928807103c64a3c92592b083c70b14319817f068228a434f833712fe28d40e6875d03c6473a959c51f146948c691882c50c6605fc1a3925100e2494a918ca3524622872958c85b255b488451452319152027c1628a2f147219cc28d875d0c6605fc92888a900e225fc815882910b64a8c9568a29249648c2956c1d7251d4a8e319817f066e0d04360869f14514a3e094925b828a43941295255839a3772929cfd104a53dae3a6874b012e061c0458f6aa3eb1cfc39b857522f31a0438a506b891a101c2984fed83ce07ac1974fc58bfe262a7dcd02d0d8537761bf854d0cde346e95185949a03466c36f837917eb219c3824b998b02309c36e8813109922a631982c523e9217e0599062900f18ac5fa47b388e6414a309c5990c2620a2162c2c50c4a28da18fd23b0b950b163d982c5100e0c7c314862d00e21d1492d867f068e45e2403c2c50e6e217c454831f058a1ecc316862f0e8a28bc2888347100e2e6264ecd1b09523402454c2c50e6e217c18f82c50f6618b431786170e8a28b464e91b3068e28a440388a9123d293e1bf897e9163159c83547b3863e0b1445887b294333d447dc48b188e601d47e247b3858a1cdc3d981d91472167c28e92548f670c7c314862d0c5e01c43a2925b147246cc3d98a1c915302c48638a30900f447c900917c8f6728a434f8759145a492c9108861101e1fe43d988a312461b1c92988069147048c92048079fce195478d47b39bba0eac5f0461390b63fb43329154858b0b1451a45f5842e0182162c31f0c5218b403887370e8a228c90e82c50a32147c28985f5255a4a3c454834725623fba2faca4711621b1c52742c591460a6450c831f058a1d143178a2d23664ab4514809f146225fc85881cd100e20948e742c5914603243ae857d0532286418f822f0c2e1d141628a390f6621048d98a2907361a7c04f897f039a473c9398829104a216c41986bd0bea1be42e7861291470c7c314862d00e21cdc3a2925b1146146428f8a2f14720d1c958c67f0da1228e3178a2d0eba1d1448f9163104a1fc44518be0a55f3f4412752ad825601d41a38ffaa4b7229495741338a12141409983d8a4770ed41d88504916707ac1da86610b9522c645888b30b9522b645588ad0b950c7e3128a370c4a296c92d92b10c5a18bc3a28a35145a0c7c51c88a325660f5451885131db90c7e31789c9145a28d414c8a1900e218b418f83d5146248ec0cf823b0482360c64d8039040d067e34e851f0eba488c362819f10c21fe4831431f939228d428f875d05322864958862514b6075c05c874d0e9604ac3ff92ad14520cf434f92212446215c0ce81cd0f7e25fc18f915302be083485f52ad8256189452d92ad18c14ace39b874502561b3432a8508a563189452d921d0c5218b403892af914e172a956c6290c5a18bc3a2820107b2484c19a801905aa09da7f6c6a302461cfc3a2880b0f863fb2954c3091b314a9e17b8d4ea52f292c52b8513149d292e28f85171495290652085170a22291a520ca410a3a293a947ca4b0a322902943c80710ae1b12942ccd10462332293cc4550162431a90ec1e903ce484a7e5cfcb1b29483e7aa850a9fdb13fc303847b0596198a7e5c2311b891c8e32a86908d8f12247f346c38d8e1c8c3614dbf8e261a3a611cc231f95362e94b8a7a9a7b430494443118e8a48041ea83d91fce45fc00d8c4f09ae061408f42b19b1634f2038c071218201c431282b10622429c5b3c947056629d2188c0710562429c51a42bd8a2e431a158c0710c4a2d9c18882bd05610c4603890c116ce0c4403886250e6e1d149438dbf05661b844a54dbf8e6e1d143708a78856343041584b67862201c43128a390e124a144c1d0c1123d228e1e083c310191c2639b87450dc10c4603890c10e120c44038862514c60acc498480da23e28c23d6c54d013e25fa384c31114391b6e336870486230c440388625045e4a1495482b08abf0d041294311a5520c421d5c12b24f10c462af875b00e2188c312873f0e6e185c3a2928707560acc49f80b30a3e114436d894d20da2504339880d0f5a1ef44308709066e0cec49d8a6721520834165829d04aa09fc13e8257062224f408390f312191c2638486c10d3e24ea406c82d0ff2164481590eb0a7a24341fc856512891c261a08e5c8db70acc49f80b30eb61d3439f874b0c2e1d14337837d0db60cdc19d893b0252299c098820d0e1214ec2a6853f121a25140e881630eea1fbe06381c68e13164441288270f52214414e82810e111b6e337875b0db614ec2a6853f251e))))) (q (q (q (ReplayFast.packedGroup 6 0xcec81c82891fa23e42318c74504e6066c0cf9203236618bc83280710c2e2c0c57e8ac1152e252456d875b0a3e1a7c19d916722c60f0c4148f990c6109f66a0827d051237ba188c7370e8a447c188859e833f067c03a92390f5522ce2888ae690e32bc428e8ade8f5701c403a81d7033e292c23987aa8623179c18847ab8e9a1cfc3a587371fa2037c12780b70d83401c1164587a23e147c2898b4a833f01d40eb80711496067a152c1cd2501067e152819f0b0d18c63a288e115ca2bbc3638fee8b0f01c47e880750336027c95783970542455c6a042a580e209cc0cf858700ea066c7e28a7714f2298c53d866f0c163b4c43891c30d19067e2c38071033e23a453c88e5017201d48298fef0e6e1cfc04f92af084a023c04d82a1042e1c6c01490a50719067e038819f1fa21b041528aed157e2a5428b833b017201d4829844f0c5e2b641398afd15da18b40cd80710c2e0f54957903907860a8414082891a750a96038819f01723f4403a90530d82113c90e86310eb61cfc39b851b0a2a2b7c46a918d1fde2f6438b91f50a7615741b6899b15d6073415246c180ea02e4829862d0c5e1d14949911e8c6301c403a8fd103364abc1508d3e833f161c03a8a751da629a4531833b04e629dc5368457033e01c40cd8fc524ca298c19d869f04e629dc3ac88b5116e3f140eb819b0c2e49dc9118281051607346e98f6b1309067e1398a7714e2115c0cf458780ea075c0388a4b04e6066c15a8afd0f5601d4769827303360ad45828a9706fa48440388ac100ea075c360812b0c62170c2ff85870d1a45fc590887121ca0e5c8c747ab83360ad41398afd04e6066c15a8ac100ea2a5c3d588b31da618c2459c12b00ea075c39f87370e8a161c7f3917f227e135c7a787148c630a643a286310bce447a3d5c0751da61b06139819b056a2c0c57785150c2e325c56d45878bfe170c1398b03033601c457286910ce621c414082891fa2350a139c19b0e8a18943608bf91be23cd494f8a67068201c430f86210e8a04a419888b305963fb4312819b0c461cfc39b861704e622dc4958a6d14e2172c22a80b10d3a145c1e182d50cae10d45318a6b0fea1fcc1b7880b0f9249047d481a314e60d4436f8a7b0aae161c1c6871884e71d1409483311fda066c03887ab04e54a7e79a86250c46185c94f892b14d229b4538845501620af294fc1d90c461cdc30b82b3127e24ec4a180b30a2e431c94cc44f0b453dee227908e9a0323b446688d511a2224c46487530cda160c34e8d0097f3461436047ab8c3e18843a290a911660b2c10686230e9a1cfc3a58617056624fc44380b31ef60b54498893d06de095c14e87ab0f923ea41a7894502ae161c48646c18c3e18940cd80710d8237c45b38fd10a3e4a7a139c61f0c4218940cd80710566253444389310b960df4337865705aa09cc1c7893d04ae375a360c07117f21b026eac2891ba94a3e5468c9715212fe639b80710c4a075c1a0807508ea3f445fc52878a3e1b82842c1ad210949967e882b09ed7034c7b5525b876a0ebc2735255916613b2929c1e903d6235c93288c6a4a3156c2984df194f20acc4a54871833601c46f847b78dba151c0ac8870861b0b348cd87b70619346e337875b1a3521ee2a0815910f5492e2ae8a729be337c413e8fd11b4109ce2ff8272a46f006406090be9c270df44984c018aaa45ea3c3c1570ce6041c600878702e934167098d0505e63602913c03f0c29463e14482811a7144f639f87370e2d419646f82c1110522b647082c1110d1eee47082bf113d1c260f481e703d644f20cdc19b0e121eea18cc74502623e2c09a8c51116614320f1c4510786463c2cc419b9472066c39b81e3058b076418c41e383c6430416248a3a50e228a162c1e30c42188c038819b20561d1430f88ad058a185c51a8a310eb6419450b8a2d123e0f0c69e918fa27242da832c45f254940ae31086230e8a1b1c095923b0a1640d476cc01d07b1325e0598451218d292e094834124b5260e03a812906823fea456c51f14961b1c456419b9472066c28e8a2e8337325c0cd81e308ee260c03a9053037a0764162918f00e21cdc3a28fd117f20d04854814501de46f264bc2c50336078c31186171e6a325c0f1898303361d1430b82c50c4628bc50e86731e6a40ac7f690a90c420f5403888a7145a28c448f90350786115432b84711db140ae1a08c969e6b076431086230e6e1d1488f859f062348dc1884c97945a247c22a8a17145a28c494e8a289307066c0f182c5230a4a22360c07524a5066e51c8a2f0a3a066a187c1e703ca092a0cdca35143a0c3c0f18a2f0c42187c03887450d820cdc9258fed2152229c16585cb05aa195c8e08a2b0ce628ec90385490dbe3fcc0cd911c8d831eec0f18a2f061e01c4339875b0c4628b464b8a290d3e1b04430882d130634f60e784590b31325e45286210c3e229c2e5874502520d04198865705aa470483247bb83c60b1469e430f83c628bc1628071244e2874310861f0e7e1d141878337249642a47f68131114e25fc53385cb192e3cd481e815714550c3e18787bb12fd2ece1b6871a8f7719cc3ad8bb320550c3e310861f0e7e1d14094834106623fb4165897f0ce61d6c083902b1052229c3dd85cb192e0c3a913ca1d244e48c44bf4bb390522ecc51452318ce61d6c7dc902aa45f) (ReplayFast.packedGroup 6 0x16644138fb3104a1ea441488030c2e49cc96a89410ce6041c2a58879054a21ac268817d0d321a6c0d285d1050a0a7296ac8b30eee1d140cf92af0b1a4b4c06b813121520b5c5bb8f390eb64b540ff880708f2470a96ac90d0e8a04c45bb873f04a600d494f829706da41dc4a280950ab600a407b80fb0a694b4e72e92af8eee1634459833706824abc96592b92527117c0e7929294fb073c53e52af91664abc95dc45d12914abe0cf80a90eee22cc2c692b9078a0d0449d833725271d6c2cc882910b6488256ec73f0e6e0a5438b4ac386e62b3a53ec75b25a237749664777833e02a43bb474b8e8a04c485480c70e9600a23bbc19f11663ffc47486230c421cfc3a28add0c82113c20c8ac316ee252c0e78a7d134648d41298b3300c601b401a90a9019e0b5c94f8777012a109414b8fb300520db45e080f70a6e2be291ac73f0e6e0a54875c4250e352cce129824d00da08b2561c8b315ba0d044a589a311661cdc7ff862314fa23940cf86410832113c47486210e7e1d1404a80a7084a3d4438d8295252643ac2a5854115864aec88f85b520da48d45994ac38c2e1d145618ae715f2121c28650eb833e1cdc39f871b070e0db40e7874521d64aec88f906d10e143ae9578ad095bb22cc7ff8a990c461cfc30b911313462c1c15290dd06fe041c41288270fe23ecc5e0916115f2054453c8add15ce42dc87583f90a72121c1e18af09b7736ec23f524b88c60aec0e7875b0e7e1cdc34e85150b3220a442d86bd0cca19bc33982fd259a29bc5d2924b0e29487e3ad869d0a2a487a16bcfed012a029c16b528f81f6128248cc94b125624fc4a38943016611443ad89189a7b188c39f87370c2e1d145468a9514c622f445d8a8101621d6c22c90350d3e4a3c69e902b025620a44128a8f10b61fc435e84350cca19b41e08a9b0a1a407c38a849306da065c5fc52cba5962b0206bc0d712951be641986f90d794b464d092cf85762612966cb05057629ea965c2bb14d1318e3ab8c62a45f073c3ad92cb0b322aec54088290ce648ba964c1cf25914b2e34f92c98eb6117c91152c7952e0aec5314439a23e10e42d152c58b3e4b0e21285a2a5834afc4a14d819b02251a95fca7105762bba6c0cd8115f94aee28c851315ce40ac57852b99ffe4ae495d92bd8a3e2bf295dc2bb0a3e29d295cc51f128d3ffe4a58fff1605360615d8a7498f331e41f38d80a56f03c427351798e7e1cdc8bc52b58caa3f526f6c73f0e8a37b2958c3c31db54abe0ab90aaa09f1d4c580474b8e9a1d2c079904e9c53349c6cd82f31c510d3e1a9834f0e520bac35e52a58662091c19a50cfa19e0fd2951c99f159a0de458043dd8bce0f7294fd0fb20a617fa940cca30c7232d293bc65705bd499605d8446a4ab2a5c5678371134148fe3ad8afca47302dc030520f891614228facef7195a0f9c76e51c39dee18e478c518f9d7e32ac1f18eda97972f2c6ca51739ce60fbc6475167960a0dfc4d045ff8bfe09e28abcae3218f151457a506583b6168a829c02105c140e62f383d49bff0bbc6ff4fc5960a26841bc8ace9f7738ec67182f71be53ed602f8c5095f726942a08afa9f3304c416b4f91a476483a7b5c8bd11d219bc47648a9835e22a2769c65724a922ce050819e90e321c428b88b29d53145c75488fd0a3a450c59349b38a2626ca754c51711fd2e6e0778b9a9b57144c5784d43839a3ed26a0cb01134a2e9457d4d3b85223f847ea4bf9952a2a4c5d2898897372e6c8bb4a5d8d122f624cbc33b158a0a944c942738c2e29744cb827317f22a024cbc985132e325c4c94bf984e61b8456248a391da228c46e4b9b8b8e0b7a561caf115ba431c5614ab98e9a1cfc3a5873715711b063a6873f0e961cdc3604b4b9dc20f8c7634ab984a6093c1a086c094bb2bcc4cd86e11521292e3ad88d5119a246634e891893ff195c7ea4919878610d43fa87f1101620945cd92409147224c37088bc908f0afc55c443d8e9a1d2c0f7c07d00f6071a0cfc1ef033e066c21e862514b91eee02080aa8f67246c22889188f5703dc1ab82da8c6301641ec443d833e07bc94442bf8d3a0f0c6d58500840f43040bf41ef83ae1cdc0f7820701b2168a103c1ef2472067c0388fbb0f66066c05a863104f907be038819f03de18cc0cd82bf108e01bc10387ab0c5e02e490e843d0f7627844f488a3051203647c848a380c6075c3a6861724e63aa40e689e512de45cc3ff4847833e07bc319819b057e1eac05c9053013e10944f4843d0172414c227921d00e2067c7dd819b11460afc31986170e8a1eec4b78fef039a1b1c42389e30512152c6cd48a38c5a18bc038819f1f76066c1ea82bf13c227941e18d8305123b923d5c19f0c6605fa318c5ff04e9161e078886283df067c03890c10f5601bc03482070c6218bc6288745033e066c4f58a9715fa07bc2c38d948f5743043188071033e3eec0cd827d054227ac54b8d3703de31ea318c19f02fd184e504851313fd0af6900923e84e71d6c0e68612833f18c40cd8273033e480c3a291b3057a0b048ac893b058224c419d869f0eb2480c317893f03b20c444a1851711450af6318819b04e6067c901874523662c0c5608949240618bc56d80b103b2185c1888455057a2bba318c74504e6066c0cf9203236618bc038861712a611e431882c122b224ec4a389310a3e)) (q (ReplayFast.packedGroup 6 0x4363b286448007044c001810ca3ff02a404f887ca2af0ec48ab51ef92de27bc1bc89da933b152c29e899ca38f267c580854715e926fe5a88b5f0a8e26fa8cbca0b0a8e25d25dfcbbf13d1464e11b8dac9953176465451738eb248fa6dbc1d91b6d42de30e90b68acb1b9c2b246c78d5a1b1a76fc6b51dbd459e2f7926ea28f04bc8cb45e98712451a217c583085d06ae2bf81aa881b3eb420642018bd208028abc5e70b95444e3ad85949b8b08dc6e24ed59d620f8476a509d810e0d7c07b816ea0f70154628506f87c20fac76a506d90ca411c26184a91a39413e57189990a822b82815c3df1cf5401602988fa9f6b06dc29a481d903a1f62794c8410c213c96576851715fd3c766598d9b046a371a788c5e9044d1e9e2fd87a70fa53b468b98e969bbb131c1dc4d4187c63b9a200c0790801345e25684bf1e1d1db626284bd0956345a026c04d0ed934de0f481e5052d31fe69b8c7f18f534f62ea8d9e9a770ae445a4d1b867a28a2654c5d11b3924062e985d91d9923ee2f482288c97192c33d48f591ea23ec288890091eb145c28e88f497f307348554bbf95fa0ae453a4ad99152421406f858b0c61184e30985170a3e27f2562ccff07da31c255ecc8f238e39ca55ccf51029929f625484c11951292e5258ec31da212ac75d4a4b949612a42608f1094973c7425a8f08935f198494749978e8a179c09990389233345c25a8cfc916705642a08bbe916349b422e906e86371a7c18d48a384be05841c28368910b1b740ac85470a4d21e607886628f9b43743e690d28873076439b8745087121b60fe807304a5211e1b491ff06c90c7e363831e90071a7c19d851f0f871d6c90547b78eb6145483d8bb88f0f4b341bf92d0863b0c740d183508f0b157438a474b8cda146c2a4911c887b40147f943198a1a2352186c94d06fe24c216bc90d06f224f215ed2cb127509ce13980a9033d09ce18c90a711660c64311830d06822ddc3a28131057a09cc46e843d035a067c85486210e7e190420c82d7052a094c09e9201223e02542118425005214dc07d84e9133e2b64576915710e24ac216bc19f063209cc46e830d0e8a0d0409882bd16ee42a416b929f206a07fc14b443d82520d0421e874a861b0c643208471061917fe1b8837313490c3618c864108321cdc139819f0e7e2bfc46e88db0f0a2afc54a869f06760c341b684250bfe0e1c4cf8acd03961e1c57188b120da40d22ffc36d152a1cfc8278391213a267c58087b715e90c3639b83190c821cfc8758273033e0c6454a8aff157e0cec34f86410c46185c82785ff03da267c56c8b010b060dfc33787c3061a2b323e1c2731602267c0cf8291170a34ec57a8547084a3a7a2ffd04f152a2afc19d869f0c82106439f829700fe17fc212909d133e2c0457a837f0f6f19bc43686dd0a8e1c123c2c8b304e6251a2acc55921191dde1bf87b689a318e4792431991661cdc1398d8103b24b1215ec03f00e62ae214ec3051a250a168f78ae484e7067c05487770a3e067c1428623057a444c14e8b77039e188430f87770eb6185c3a2859910561de43c280cf00c6094c26881fd03fe025413987c31f320c6452590348f87073c3ad8599104a1fc4414880b0c46163430b8d3d0676265c4c98847020e2af48158aba8f532a6c19d8ac484e7188c310861f0b1a1d1445185cb1f3209ca3c2c623016202bc536429d857a0a143bb819f0152147c19b81cf0eb61cfc39b85991052216c14e88030c810a760e7875b0b3220ac3bc88250f520d0419b86230c42187c2c688a30f0a02bc0678063053a07940ff85cb04e709cc815922e853b0cdc3c2875b0b1a1cfc30b864108321094127820d053a095414b836d072242745fc8d411a3637743d7c53f13391e163ad898514f6377453142bd850a444c15e42c999c637cc1798d54857b1ddc28f819f01520af45bb82850c42187c3bb88b3033e1d1416481ff0c8248d43ad87af01ae42a44868887126225342e5878505aa24f2268c285033e48d432042c9857a0934142862304a63ed401a819f116616345bb86170e8a02547c88918857b0a1488987770a3e067c0548341066e0a143bb88b3033e1ebc32082bd246a0b2215ec6230c421d1415e84d08f5f0f143ad894d121a377449844d18c46163430b891885931d6c1e28599104a1fc43d488290f86188c319827b045e185c127820d126224ac164893f12761ebc059843323263d8c94a4285833e02a4142845f110a0a140e792af0eee1d6c2c6819f0c2e1d142cc8879104a20ac3d48779258e26bc19d89a114ee4b2c0578a67019e0834031829d04a6134412a8295259a48648b392110a9a447436e8b8515ed26be14292af110a21e40e787770eb616644158779258e4a4c53e92cb09a2018c06780af14ed13463a290a9033e1cfc129829505221342442c58d11664ae2268cadd0cae134243cc2850eee4abc96381cf0eb6166441487e325a21d1443c833b24964b2c95f888504a6018c1d583f4910b1d14533821d215204a40988b7711663ce40cf81fd03fe025416b8029100e03ec1ec850c90f3073c3ad85991052216c39f87371ca229f4401c6c3084a26ba142c19f0152163445992b911664aec142469983fe094a142c8b3050a2522268cf291fb20da43a042858e8a22cc969877701ae299c1068931121a221449583c50eb6) (q (ReplayFast.packedGroup 6 0x4b1a224c49718ca113c4ab90652186076c39b87670b3a257c22489dd88364b8a4abc49718ca15fc22789570b361d9c3b4876313b9255e24b844f1c5a125c2b58a7f032a31942bf844f0e6e1d9c3b4895f12ae3da42308c55166129fe632857f089e06c42ce81130b461da43b1856712be02ec4eec95708c22cc45ab866d16b1257e2c1857f163a2c2a4abc95712be19b44b04497832a31942c1857f0b0215f459e8b1b13ba0f3c1e6850325ea06c40e180bb017e03144ae8a7f08c22d4424b803d006a45fa24bc57d0afe240c2c08b3d076a15ec0148497091603c42e58b2f170e1b945e3857901520acc52852f58b0615fc2be8b1b089e4bd47b48581167a27741e68903076a065463284090b9612245978c5598aa312c20d84c118154bd62bf857d0b022cf44ee85031206160c58d83b5032a1cdc4038489165e15fc2be86cd189614745a949dd8afa15fc2c18b1b0b022cf41da844f25ea277422552f58afa15fc48185831636160459e8195089e06f495d850b0e8a1ab422292f38812172a972c4a5188612d425c92e4a5e3075c56c46a1888a111c39f86a0a24f14c4299873f224d42d60b690b4a5df158429848f98ab623e247fc5810afa23f42c18b130afe2cf447f873f100e123492852e997da2c6258ec5830afe2c726f6cded08891bae37586ef0b95315662a84c709964b9660591b1171d2c7e3b08642963b2c743368b1e984300fc0554c05898e311a5f5c7670b352f1e5c584c5188d2e1e25e84cb170d17ee2c1857f00f217ec202481f8532475a0cacc6525c6317c2ef85b50b6617342d8857f0afa113c5d68c4b07e20f945b88c21007648041dd81950836101c62a86fb097a2cd459787630b35065661685f707fa1fb47b2876b103e20e49748beb032a310c2138c550df64b747b784cb04f60a0c5c78bc7202242045ef41958afe16043248c0525ca121462a84b901c206545c7481b87fa206c96e52eda4022db2922c76524894bae2208630a5d30a347b052e789ae404296ec57f0afa4b72972c57f0b0219241d652e398160fac6254c058afe160432484b125c630141d652e38afe15f437d84b10aa14b860408028a5bf01fc01452dd8df6154296dc07b25b302047b443fd8b0615fc2fb83fca5af15fc2c080e70901206e7b2881aa5ab03c401442d18c9a0b4291fc577247d127629784a1093a1ab488f52d380d23fea7afc0471ebd441635c866d0f4f1a3c78d4501a20a14020f0c1e10f4d2e8e01c805317454b4633e8683100d4b2e1d086ab0e9d4afe02f92bea58f07642ce4f2d8d521b3a66ccf2d045932fe65f830b05ea336295fc5ef07b14aee358850aa5730ed424585be997f32fc17b8d48a53f4a7c15452b18cb60b72471c8e321a5379e3368de6a55f197432c874ea53f02f413b464588e21912947c6530ca21d3a93cc5dd0d2541ae375906aa4df1ba41b547038dba150c3814e558d4e1a942e54e3f9caa397c25a8e3ea42f1ad490b525b868a21da922c6a90d9949061a3824ca3ff1aac8d951238eba448a208c411089945663af8714a247073c2318598a1bf19f45eb50c98d52142a85fc5b10b6a04cc91e84a100360f62682cd0513d540e67ff851d050b0a144a04f4787aa40e4516c5eb0e9d27ee4fd8a2c9db309247eb4eb986760af273bc4650b3939be96389309a0b272c15d891698334464156862f20712ed63b3859e82bf046408a83a30b7e071c0af90cc9643466401485bf00a60ab2516ca9913f219dc5074929846208ec6d4492383ce0aba00ec015003a01da2fac06d0be9248686f8334915b13c45da84e88eff14742a18f1683f300bc3bf81f88fc33b1c2598eb88adf16f4348455987660ebc21441d5945e3d1c54741a9945e49145724153a4de02a404f8093014a15b45bc81d50b0a167c2ce856f0e6a1ccc39d8767089e119421184190ab2054c1d881a91ea222b42d885bd0fc226b402a8fe7219a00a424589af02921a2c1248c2f252923d651c915916051f861d88093014a06a47a892790fc2016486648ad8762024c05281a91ea2480431887e08353170476c41538e6a447c39d87330ea2054c45681a90b7200942e484a30d1a32bc2738870835302a404f8093014a3d4455c814716421f841a08191022a06042df88f506d2480c50e8a41240e39bc73b83e3035123d613892a106ce170c7a548ad8b6e171c3468caf24b623d23f0c09323fe051a0a9c735223e1cec39987510152027c04981530152027c3f080a9013e024c0528921036e4a3c89188ad1ea12486054809f012647fc8a98149048e42fc90148a18d3a145c92047e180c606a645081a90fc202c451647e1924224a43f08922914328c451b8a2d146628ec51c85810d3a0f0c28b861920c61b7460c90c882a71cd439b911f00da06e40de80c7236646644508141048e09240cc82a906da0e3c1aa929502a628c46828a3882a71cd488f81531286252c682c5171795054e1608aef02a62b6c1e185171a094a5650e9293952e0b0449848a18292064408a811b219a1a3c2db85c71fa20b7c79988ad11414a3e7c38198a4fb16f43185279a2fe258c0a3527380ee013c02a844aa4df2de4054927ca4db186493c524b80aa01da91fc38b0e3948d63738944a45f15c438e5217826a31847be9167242d486639f87330c7d48460948334a4170764089c7670b45) (ReplayFast.packedGroup 6 0x113c205843f081e0654895870f0ab61a4a249c44f12ad10fe21f857f0afa2bd221fc57f0b022bac2058763087e1ae42078735032a113c224868b25c6136426f8b090a1110fe207840b089e10fc29c8492887f102c24b840f0e6e15fc2be844f120a240c5a9876516a21124230895d017610fc9798f688a730cdc24b873502560764963814925ce3f9a249c40b092e103c39a8195089e124c90592c70ec63f9c26a84490d15125e2bf85810afa2cf43b38b408927102c0ca857f0afa2d4c3658bdc8887159c0edc1db0b39103e207857f0b022bac20581950caa1cd47f3440f832a195420587370e66113c2038445092e3da2205c195089e102c22189dd081e1954328857b092614e428444938afe15f4249457b881e2774221840b0afe15f420384938d8e2cba207c449089e277435086ef0926110c205857b0afa23e420746ef876a0ecc1d88dec881f201c4a88b250dd6172c2078f69038623f43a746a18926110c20581950afe15f459784df25c5124e4ee8443081615fc2be8493120a2cbc48186a10dde0f34363844925e51bbe2bf840b0afa110c2498b2f13ba1b1c22189dd092615fc2be86ef0d42240c482844f100e112c0de840916151bbe45c81948d43110c249857f081615f459789dd0d8e110c24986ef0afa15fc4818905100e1a82377c195089e176c21446a18afa124c221857f089e257c7b4449393ba06542278407224e1a841da8655090e0f3424991290dde23fa249c1950c4e124c97149dd93ba102c221857d0b022c9c2bf8b3d032a113c203912709b210a24eec4430b0215f42058b270afe156c59e4443889e38b2205c44f0816166c221856b0815110e0ca84a508861ae4347494f82da1bcc1b344438886102e20585810afa2bb2221cbed081615fc2c0844f13b9102e221840b129e15fc2be895f817625742308f7916a1253e20581b1253123f639e8503092d110e20581c30af60654221928f037a06e4252844f080e13dc22283b1079a23f4354874f0a121bbc29688ff892610a247ec4a50d1e0652221c40b037a1d14221850a9173176c47f44938bb63d6c00a85ca887f18ac1e6844a88170654205843f0e8a124c455c6551fcd124e3a28627094a065491e92e30bb63d6c00a9156887f12940ca857b089e3da4225843f079a4b8c1d985db1eb60054979440b889e102c4af443fa51e195432881bf0a11102e2248195089e10fc32a87452476189c315840b0b9511260ca85db25c510fe3a28a7f0a1210fc29c440b8c5e188c2be8bed120e22e4230888b01420ad44554195889e1124205926b0892102c2aa8195089e112420588fd0e6a2c5458e87690e6631942c1859d035a076c29b8493161e11844a74195889e112420588fd0e6a2c5458e81951eb6155400780150b3a06bc2858b3107b12c562a9913f161306bc2ce49518b7a17041e68b2491fb102c22485830b0223f44a8876717da2c5a4a8c44f081649ac22448fd8816112463285830b02113c47e89510cda2c242cd85a30aae06c44af8b18961331944a8866d081611242c185810ec64ba24a8c44f081611242c18581163a2c242a9859b0b3a1da40ed8b1508c2254258ec40b17da112247ec40b0892113c39b926a8a57059c01444938926130425e84ab180e14ac5ff4493980612d42638c3f0a56311a205c449032a160c2c0857d11fa2c4c47788f1163a23fc2498b23077e156c24386b102671bac09985cb081614c2591cb2307ca0fc45b54b2398360f9c5b644938afa160c47e8b1d0b02447c5894133892604ca58ec57d0b0623f4477858116262cc458e8b2302671ab40994b31889206543588c4b25c60fc45b883bf0076156c89f81b708192c8e2be858311fa23c44778581162611240ca8c6507b21bac2e5800f163a04cc3548b231662102c9284b318afa160c5868f5b0a3a30fc25a8c02963b0f640079201089206542438f5b163a4bb41f68c02964b201c222844b081e06f4585d2bb0b9523fe47f8c0307be306a47fc3e507d62fca47ec8fd16161124243819525c60efc5b883f1189523f69718c4b0892101c5858195089e0f941f888fd0d422dac26983be91fb112420385810afa23f45858195089e2c941ed800f00b23d6c47f8f68964b0ed431583d11ed22dc405f83bf0076432a585c449080e2c2a58ec3f107d62da2585c44f0892449c2c0857d1616065463292e50ab62c9a29cc1b7037a2f9429c4b0b8892113c53f8b0b0e8a1cfc21f91810a112c2e2278449161606f44af4b0b889e29fc22485090e7a125c4afc4071ed1125e0dc84410a7111262c1857f0b0215f42278449092e2cf458d895f16162c7428480bb0e6a2574230864316a1257e24b844912bd2c762be84970afe113c2248581167a160c58d8a7f079a240c48281951ed22c2c28486ad25e52c2e2bf857d0b0204ac59e4a7f8a0e14140de87450895257e2bf857d0b022cf43a28fe6892f15fc2c0844f092e257c4eed20b1681257e2c0857f1ef6125c5a1844f18ca19b44ab8b24892f11240ca8c6525ca125a47bc1d91f85125e24b844f089214240d785a30e6e044c2ce81bd1ef631942b3895f13ba3da224bc44f0b0615fc39a87450b36168c0d884971ed2159c58544978892113c39a85a3035e141c1d8859b0d621aa43568f7b032a31942b3857f12be23dc9794449892e113c22489578ace)))) (q (q (ReplayFast.packedGroup 6 0xebc1da81e111a2139c94c868c83c30de40ab86df07321d5430c845b0162160c2a7817b0e0e103c3c1860903c1009e4709251119a116c1d783b3085215b42b58567004e224a0f0c7c70fe220cc33490d321122f842f281e0804f234447685c7004e16dc45e91bd0d264492955c8e1110e4944466845b11ba073c955889325c64ba447690dd25db209c7d992d58a9a0ecc1da92d4a5d323843ae9251119a116c1d783b3085214ec2b0857111b223440ac886b25cb041c45e52e3a4a211e2970c7cf11b14b7e0908318a5ab05ec46490b511b222f41bf8bc0a5770dfc45e52ab91c24a7616080a9114d4a660ec8bb4a5171aa491d52838396054c449527587660ed437392eea4a318bc928526b91921b7485a88d8a163236489c88928e4b0f0c85885130e4949461d883b3018a113291ec1410da53c3678684b71a4d488e7828ebf096a3c5a907c3b1076a47b60958506a3031d8438d873f0c7d455e3118444a273058c7d64c8d875e0ec47388e7907c63232895c887114e0acc45b512788ce111238fc0c50e3d3ea61838d4e9e4713e47c980f71ee538ae2d885bd0b4930360ab81cd0eb614546068829104a209c42d87c71f663ea40bc82e905ee45525fac6dd184e1d4c336881117e934a66948e2b05ee3c8a886c345221944867a68f2aa08707448a94c5188ce4afa4fcc9f9141214744fb49f98a3e14644fc4497892e3a946284f099ca6363417c8e8c9d4b4afc6b5c4670c81314624b8f0920863f32594d1191e5626b237ac76520a9125e784912707462ca402a84971e5644a44d683d918a206e40d881bd017216c42dd85bd0bd60aa48338013006e35ac12f82e115ea37cc89081331d4a2c6c366912b0dea44fc349512b8dce14e425051219d4a1d9c23c895318761b2c0a44ea5869205226b5c0551e1244a405c8a5a892f015486791191e9a3c2495f905f0402125c59483b1224133d667a8d6b06163a926a9cd53060e284a6a9cd53199a0bc465c4d5385de0c246a95121826a44847be51299e56314415651279f6e41f42d892010522417a3f2c7e507e944861d181d700de071c07a80871641443e28f8aa69f9b015486746f59f9a1bd48e9865d163543b695784a09e13015478490cf806a01da865c5eb0d6a474a0efc69f03bd41963ae8fc2a00b3abc77d84cd1a193f760e6854120753f0e28f90ce9e133c248b390c101423aea784c0d91e113dee3b386cd16d61b525a0c5eb0d52474a494c92924ea2d02784cf090eca190c65fc62320f51e7665f879c9e1302840bf4ebb9d7605fa3f7c1ef0fdd3aee52d819f163937ce6f98a969c7b19543494cdd9a4a331417a8cdc9be724c416189ce947f249c51f8a549bdb16cc8f649f393e611645034d5181f63df267ec655094132a6354920e920324046548d7899c319f434185ca993b319c8a04c8188123da2623cc4713d931560e8815f0291311e58182c3129530fe7a682ac986f443c61b8ceb098233da61bc4c3098a39d260dc2c313c52f961bf8ad297bb3cc47444bd79c7a12ac7234bc79a0612f467e4b87851e48b25b6c1e900aa0ec401a92de96d709248d04b6999fe13147674b5994de0ae45724b5794de0adc4a04b5199920bbc6a84b439af208c46da4aed8b862bb2417c82f14ee0adc4a44b419252356a598c62504e52c9603f829690471cd4411440188021dbc3e94b239f263e2a58ec0b905592c6e0958b198d52142258bc0b10a26418c89c9122885f0e7421790b6962b0cf45404b0f839e4a2a585c76120a92c260cd863e95eb1ad4941479d8f3a35f2576c26310e915a62b487630b3d1bbe377904c95d7176c3494a7f85ea0c1c1858cd69427284c17983051c15284e67b82ed19c11e86355925a8d8b1a7428b86c484bb1e8412e417b82ae0de40bd4a118b66170c34949dd93de0b0c4a649d19fba1a32307c2830ba608c414d86390c1d257e4c485ff1329254626e8f26924730dc1084905873e0e42481c2cd1be516262c490ec91ff3ccc54c46458ed2191223bc76908ee190a47ec167091e14ca47cc03725a923c628f875d08ba4aaa294c47f220614a245cc5b10b7a1a4a18ec373063922ae35586d4901327444eb42d181d20b423dfc745200a0cca3cec1ed197e38441798d028f2718e47cb470583d2248a377cf7d1e991a8663091671dbd19461d187690c4a1d3a2d4c76506861b522d3c6ab0661169681a863e8b3b0e841d18a11059a284a0c2c0371f0206147c3457b8af6348c76184b71e1115ee64e84c3095a3aea2abc61d2539077e28f875b067a083c910922310ae0674640404d83be013229cc68517ad096e0b380fc842714e42d385a50426096a29cc1f70a721e4c2d48f6304b514e63ce81f6863b0cec166869f0dbe1d4c337831d10ae1afa295c1d902910c763df87c70639125e8b380c5257d102e4098808832b1a1c33f85ca82670e8c316874e822704cc0ca844f25c6044c2aa852b0bb616742cd81ad0ece125c32a84d90d15044e0ca92e30bb604cc20585830afe16042278b110a72137c2b581d90b46044c39a88ab0d1514e622792c7026514ae3b185570b35125e29a87330b3511262b0877482d705ac295440d806a4b82099d2e3089246e42be840b0b06112447888ef0b022c4c2bf8b1b032a137c24383bd0266103435881b7227d10fe0e88146881f4484382440b8892) (ReplayFast.packedGroup 6 0x7e00f8893004e0784163c0a92255078600f81ab813e224a0cec3b10766455a00fc573004e22dc1ce842d11d20b1c3a9847f09fa23740ce842f109a1f2486a88a7003e072c0508886803f067421688e90ea615cc23f8027116e0e7416384fd11ba10bc42687c922e20b2c39881570ac60ecc1da878d0242078446a8123118a06ac46c85550a621cf485483350682007a0d5c027116e0e7421688e9058e1d4c2b9847f09fa23742178731033a055c2b1878d08d6078446a88370fce0d2c0b886f70762151c29381ab1a0213ec2b38eda88d713f446e81e111aa06741bc842d11d20ec41d98bed08ca2364222854717ea1cdc16288d0885f15fc2c188d917da23320cec19d241e23520cec42f033a11ac21688e90ea611fc01388b7073a15cc16383b50766232485a88d90afe20d440588a0885f11ac2b983b50766232485a88d90a8e056421688e90ea60b1c01388b7073a11fc2bf88370fce149c84387f90e6213f446e85630f1a078446a8b99085e124c46841e182420782235c3b3004e22dc27e88dd07622334235846511c2499415d88868ae70ecc1da86df24d513f623f842d11d21d4c1638027116e0e741d983b50afa07342a68f6b0b2a20944168837233649aa23fc027116e0ec41d986170c3618744709127119910b62b1847f11ba1d5c2a6842d11b21b747b58159251623540e6857d004e22dc1ce859510f620940918811118a149c355925b09fa007c41985a90c3623822b1c027116e0ec41d980af0166221c466846924c910b62b1847f11ba0ec41d983b5216a156c2988fad0e7e06e422688cd11920de42a681710dee0ec41d988bd0722485473c842d1cfd158e23f88dd039a1d5c1d983b511a2158c85a88c902ae0de436f85b71179158e468847f11ba0ed446c87830a9a07343ab850f184e440c2ca447f804e22dc1d883b308ee238494588d50b8e23442b188d908fe309c443881508e61fdc932885f1199158e2aa8fad035a2ed223fc0271e6d11de238920a88d70ec41d9862308d61112013c8bd24a2233401388dd08a211fc2b98893076a0ecc2b190b511b2056447686dd004e23743ab837f039a16dc46885472076445407f86652041009e01384770142171223bc62508ed1716013847f0ae60e5c45383b3112623b41bf9251119a0ec4334456388fe009c2b9889311da0dfc92888cd004617141d883b3072218242b188a704ee41d4334c8e10c1639f4741842d08e63a2a304c02708fe15cc46488ed1126494446680230b8a237490a845711c241d405082768ae7009c8618563114e11fc44988dd039a0ebc1d9857311a215c40bc842911b2113c2a081590c1115ce46e847f1126152c2b18027075e0ecc2b9842908fe224c2b088d902b2152c45381cd24a2233422886099ed642ac1bd88bc8ae723741d783b101b210947b5918e8ac70284013447f813e009a207ca7f142507861d883b50a0d05e61d983b50f9d056e85690dc804f0ed41d980270e7e056c29888d902f2224c443862511c20b04453873708fe23740f088ed0a8e1b743aa815903960ebc45e837f0b6e103c468866509cd078644981cb0c4a1cdc92888cd0162078223fc3b5076614c446c81590396238492888cd08b61d742a0847f104e3ecc2b18bbb176623b22b1c8e10eba15040e59251119a116c0ac847f104e3ecc95d916082f3009c31288e1253a221a0adc0270c4a238444382c1114e1cfc3a29251119a02c42c183b1076a14ec0bc88dd039e3f2441288311022182444985630ae6228c46c88d111920e640ad885525be1e32304c0270c4a2384443853b0e8a05e446e8fc9104e3ecc0e7860911da15842b888d911a2056497281768c13221c29d80270c4a23843a2817911ba3f244138fb3039e4b520bcc55511b215ac47686dd0ada224c0ac856711a24a0c29d88e1257605e4613908882f30ebc1da881910221e2c43381791fd203fc82342c787620ed434f869d118a180c46a4027804e18cc4439251119a0a641d983b50c1223740e784590dae1d2c45380a911260b1c47687030a9a209c7d9817b232a19a2163cf6b07660ed437b82c70a824b82163c459039e02c42c9882b0ef2033c0328ec9058e18443d8883a8e97009c30488dd0dae221c011801704f602ac3a58b0b11d91d2e89c88d91ed649444668459039e02c41d783b50eae14fc36e8dbb00c646544748ec90516323488e874b0322199427788d09d930ebc1d88ee307c63b22381d0dd22d242c236bc6d7004e46542bb88ed0c12237444381cf24a2233422c856311b245a441388510dba1d5c2b988d111d219b43a5870301520a2c45346d78a7649444668887004e182446e8459039e224c21286d722021d4447692ed08fd422691d88d49ed70ed428f851311d21e0e58d88d48e0f14ec86e859311da14642b888d08cd3232485a88d9117a3dac88a46098ed242ea2acc4710ab1171e0ec91648b6f041c33b87ac804f4aac443928311c20b044539251119a02c4054802711da1d8c0f0d16d119236dc4499251119a238446881570732160c1d883b5117a0dc408381750f061fc43b890630242141c46a402791c2221c16088a70152224c9558027084a4a0c92888cd05320ecc1da86f70eaa078446490b52146236445e81b102b2151c36e837f081e3dac33b916511a1078637b889311c2221c2e385b7074a)) (q (ReplayFast.packedGroup 6 0x116c93048ef8a0a318435682de8aaf298c5468a810aae2a42476c7450e6e1b3a0d7c5530b3e06bc89f48018bce28b221ac6c3099e200442c440b881610d2006c00d18a923a60068ce091cf003471548e1801a3efa46fc00d15d9237600688f8832b00340ca440d801a1032375c00d0dd5169600685a482d700340b548d9801a2c8246ac00d21f123460068e5482bf00340af48cd801a42e2464c00d25a123160068ab89183003487d4807801a201a45fc00d231922f600690f6916f003447348b5801a45da453c00d2315228e00690cc914300348a1489f801a3eaa449c00d1fdd1a560068694911f003487e488d801a4442445c00d216522260068ff090d300344344887801a40d243ac00d10e921fe0068fc690cf00347d146e3801a1b8a432c00d1ea5217e0068f508e0f00347aa4029801a00a22e5c00d0b9511fe00683a318ce28648a0446f8b72172434681e503ce31fc1a288c3045e115c15b84970e0e220c30d846f230a234c465847f11b51dc60f581e503ce0c2c69845958b6a1dc2249c4bd0b2901ae0358492885f1a7c2174855870e4382426c36d1aa51b163ac86c48f0b1b9c3c245f5818217d2188c1d906211d2e2e4874a88ff144c23f400585060012011c0330045193e373864e8bb3176469e4651824e4b4a2c2c5850ca120ee35290de906f156c835411382262e0241ac11317f520c60898c389033044c61a481582262f3a3fbc11318791efe0898c248f63044c618478d8226305a3c5c113186516fe006829908ae16fa3c1c1cf1b751dc62de8ed2857f145c15f44398a8e4a6a188c43906211d2e3578f988e0b07ac5cd41e38a26078a36bc7531d3900162e980048cd3131468b4257a0be42820efc1e903ca1b5c22b81df0cd2095c382470988ae220c15d88de817702ec7b446d783be34dc452836f1175077e0f581e903be35cc463432d86820cb2334cd371149182622b82b31105077e0f481df0c1207940f3866903be18240f281e90dae1c166ea8d388daf0a6c22b41df91d6182413d81eb03d20e0436b81df11211b6636c86dd0dbe494a304c7050c122ddc1a3870883c307ac0f3834303c11c2645d88eb08ae17242dc81e703d22394346866f1b620a6c6eb4609914a1c2445288eb0c1222441bf88ba8e1302a48a6470791be115c14c8d3a8e0b07940f48297225a115a334cda31a660a0c6d74457916a079c0f4921308ad186e09590c888af22d4334861b08ae1c1423c445788ae226c45a91990e8a1c2446188b52332079c0f48fa70e0e237c0f5873f054e06e41b588c716ee22ec19b834711e22392398c33716ed1c1e30d88da8e0b079c0f48fa688af22d40f381e91f4e115a22cd26f0719115e45a8669243a1c143838457111a1164479470783ca079c9484705916a487430d89070586222a22bc61b116a19a4382845711151c1630d88b50cd2118c22d88ee8e07352c6ac82e91981115e22b88888daf22944758377118d19a6062862f0e09186e45a919903ce07a415381b10e6e186c2cf440b8816215230dc8b52332079c0f482a703621cdc961461783d607a41c38d7282eb055c0ba460983d607a41c281de8a4f05b429346038eb648822e2d0cb10ed16de31287be803f411c432906d003d16a644788c10a8222fa2cac4c109563ada2bac4bd0976129c75e45458a8a153c2a58b548ae70de454d45638a263a5a2acc1cd0396251a293c1eb03d21bcc1b54525905e341227fc00d037a02fc061814d11f2052227ecae51836250227dce7307c6323a249c21724711216006867f0d0e462a23fc61d192d10d6351843488fb07642b58bb488eb0a44129446b8e7e1c620d1c4ff0346409a228c75b0b2110d623e927e88671da4716442f867a4b22216c7631b6d100e3b083df966218fa1e3c57509dd0ed61b8854118190ece2b88428876301d46bb41e38c3a078a1d7c4250c810e965eb84c109523962197c1b702910c661f08e7a858f176475941e18d560cba0efc16106c5077677b83df1db906ae2c0857f090906762ec840282f30c1c1828d2482ef37e417a8e5e82433e0c29841058056174c0ee81f681c70cdc0a540b38d5616a2013cd35046231f2011c5d903ed007e69284b71e15005e39e8716801b003405088a7004e22dc00b800d08ea0ad44704017802e23741d8800d076649944668451004e22dc059861d1ed615f400f88ed073a0ebc1da92750046027c46c88930a8207342c988250fe21dc421a843302420f0c46a86030a1a231434b86a911d21d6c0ef8833113e149403a8ca107c63ab2011c01f11da49d446c800d02b206aa00bc00d003e430c476400d804e3ce4443801f11da005c01181790aee10b44688633084a02ac0ce827b119a007c476856b11ba07842b088d90afe15dc4498159039614ec23f8027116e02bc1ce887f074a0ebc1d88707104a209c41587f10ee23ecc3bc8435086605dc06783c707f6038c0828063001a3ca46524179885a234400f88ed08fe009c45b8887015e0e741d783b107660ed40bc85590852236446e844f08ce15fc0e7853d119a0b1c7b588930b260564855882506da1fc43b890f1086a04841e18318885b007c4768761110e0ebc1d9857102f2156421488d911ba113c0e78f6b058e224c0ac854121560db438d86e911920dc445e42c7804e0b1a0f0c44f08c61164470819d1199) (q (ReplayFast.packedGroup 6 0x2ac2d8895b1ebe3b245eb824511b23cac156815d240235dc6db85771cce311470982fd152d2f5e13d8eb3050e3f440388c67007e02ac76485b11ebe077c128879f042e4afc1ed80c517ad3b2613d82871fa201c42d88f5f048609247958eb7855a18c43cf4eb384f60a1c7e8807118ce16cc01f81df163a41fc10b8bdf00520594756c3a310be241a74ec1b30386037a56cc0df03862b62746c083018d3a2e71b8ea30d763a5a741c73b0e9a18fa18cc3191ce539fe739902b1d11377e6ed8ddf07c6320a73dcc8f1cf60f9c74444fb89f639ea709c2c11c26253273ecdd305023a8273cc07d0155397e47691949cb3131c7514e558ebe1c5a71ec165013936de0dc8db7228138ae32089529c37006c46c4df9837206c40cc4dd78e7a1ccc3674db180fe36c48074dd598aa33026ddc055257e44a26dbc4251aed36be46a8dae9b6301fc43e818b00b6227a6d7c1d10ffd338e71d830b19c50b6616c85ca95432a847464da3847a323a6bbc035036216fc6b6c1150331354e42f8a42850f0a1c6a9828b1b39354e1438d689a7b050c09d81ee9a77050c69cc13b013934de23383d4850f0a241438ea09a6b19041514d338642475a698c45f152934961818d6c81671d947f580b3119e08b268ec8d50139345e07780289a0b013c93d4d038bb6136471e4d018142027c5964cf9802a33840554ce59df20a246c34ce190be3e5255fc33b157d336692c8a1c994b05ac29a4ca1a23e4a5a64bc2a9054530c63758530932330c48e541f385fe08ec0f9417382e61c044c84c8d824a03f263ec5d3236d318e7ff85172581315617f83031b19208615b8a628aa31544410883e955b2ab454c4b959b0e3bec17a8e1a95430c2c6764a9f86163a6232dc65b05bd114e54f845317292a7e550845d153d31363008412987b1c043084c39856e29c261ac2b3153530ce7c98c31a1022e22556c51f0a2e2ab2482c1c70e2a2412612ccdd06160bcc7134c1b98360bfc1738cda983733941798df6982f05a4368c16500511a9636886a505bd27c62898a908f671ecc22a845f13e1304e76a8ef68eff1ae437b868f154e2ac46f3877e926b1ae449a8933126e14fc6f3851b1e2d303e0d890bc981b0e84094809c97f7405c1b248ab8ece22aa5fac75b039e01947e14bd7874604ac0e8815f0ffe051403988d4920f075c05c809c881f103c4838cbc979f09ac0b490d71e812ede11e8cb6976b1d8c2b5859e812f153c04b4bb383b22e6e0958148970316fc1574b5580b6015c04e4b2b81f619843be4b278522256a590c8eb03020272576c4e32379246648c8aed1a3a131c67c4aed895e12c46814919923234aa55cc347029528664ec89ce836b06d450c4801836a2002529c1b5256111fe0da847e8fdf06d43f74a49836a43b2521c1b5208500360da800c826706d40994185836a06124c6c1b5181d057e0da815e83df06d40f74973836a4aba489c1b5251d24460da8f46921f06d466c48f1836a419a477c1b5259523ae0da8f8091cb06d47c348db836a304a32dc1b50cb5235e0da9152913f06d444f40f5836a03d2446c1b51119234e0da90e88f1f06d43c7487d836a21f2372c1b50dc9233e0da900690e706d4439487f836a21fa3a7c1b51f111b6e0da8f708c8f06d432340eb836a03aa0e3c1b50e9d02760da81c6812f1d4c36d408b836a025c045885f013a07441d180b9038e410c46a8217248d232e15b8942918f06d450c83d88cb316f432c8335254a4252461c46313e122ee2898b2a914b0a444c585b31fa1226e1488fd29123137c8d742b38566153429f898c91070a0c5c14881813e02a4151464b976e3db432547c38282093a3b8c53f12e5192e2eb82f50c951cc62fc8f9a8cf70c1c14681f50f2e1e54421883d0cf616b47b047099226243c29f8910859f0b3c16346d98a2e2c9a33aca490a7e290a335c5490a7a294a321c01900ed185e1598ab48c131d148ca45e58ae21a1481145b98ada45d2294d16718c1149e149818f0c2911de05f80c311410fee477812f0a0d0ace4c78547156100763b482c4802b22ec2dc81e503ce0074472888303c2230c34f87090e62005431182b311ee236a159c1cf08be147c3e190ef11d507860f581e7068240ca081c1e503ce093a080c33b11e1005600a888308aa232a026c4870a0d005600a81e108ee220c08088db1122073c2be8457015e077c1b6839d1102232c463861d0a4e185c46b88eb117605642a090dd0eae1b64026909282030acc441404d98c6445441285291fba17dc41986750cd61dc41fd810302021794026447783c2005444888db02ae220c38488cb08ee056c475447788ee073c22b81df06da0a643b088bb0c1209cc47286430eb640f428f84250832078c83b88cf11a6422c46b460983ca079c92042b388ae0acc45241e1802a077c22b81e503ce182444184771196229446d85830c3a0e141c588c711d622ec36f875703c2230c18e924111c9078622b839d03d6079c57a81e111a6239428a869d1fb62c3a00ac709212200522dcc477110500560a9801488ef115c15b889a802b22ec2dc85c9002a11dc346401d849e07940f39241003900560f581e5002a11c461d40158ed2009400a82c5023d29fe1808a98945b217c0a34a1980ba3132509c1d10331241e6b682f71a8d23e606180288a5305640e6852891e7) (ReplayFast.packedGroup 6 0x3d6403880db02a206b40db9085030e113c1c690c3084a1ba40b69023120a1d443af8b4504fa483495e8b2884fb09fc1b682b5184229d47ee8a7281b709ec13f887304e207040459203007e157c7ac85b313160a042d880db04f9157e39d839f0e8631a206dc0db08d2231a13ec2710116480c01f827b1eb216cc4c582810b623a7497842718116480c6cb824f0abe0834066808b04fe09ec13e807f131609c42dd835b03ae243a439c27b011621cc13f4c25a3ca0b7a610c2b513092ca613f836d24d24832439c881072d08068ea81b104010e4e06d80d30139080695085bb121d022e0458393040221cc31290750512433a439c08b04020e4c14c845704fe09ec52d907f24261cdc39f8071033e21cc449883b1651080610083931f4e0e4c82f808b04f64afc61042018726022c13d8a5b20fe484c1008c2184fa3f3c1404bc38d66071a594c38f05aa2fea3bfc3a305523d0402b877e95f3015c115428980320a222f2c5e50a71255645081468b2f06d41eb439392aa41543b086410c4a022c1d1827f04f601fc1c9859716522be22cbc0d90b2e2e1e01a88f095f309ec13f895500fe18948608b9315f242641564b29a28a108c81f864104fe09ec2338e7d07b20f5c95f85bb24862bd257cc08b12aa09fc81f864108463d3473e495584f6022c52d809f04fe255413d838c957f1d7c477495583ae02e404d89548eff233c11541cd839a072c48d45898652071a1fdcfa507f50d762648918815b246426690248117022c585808b015a3e9c10a821920c2015c0de90750c4a0a6422b827b06ba27140068c9c86bb022c05690611f4e015c05e829908ae09fc13d83971146303c121827c815b022c58580ac8513003c70d41f18b121ac42e540ad970e022c312829908ae09fc13d80ad0072091412488e11eea008400d81b1037a0e5c451814883a72afc57f410b9bc21e0c29f8af8815b2e1c0458625045e0a6422b827f04f60e5c1c7835504d60d6c036807303a2217c4518daf11b2255492080e101fa02b495c8b29094a05c432286410846074c08581f105123b320f8cbc31ae9042e0fc828903e209643ee8781021634b20fccbc31b29074e4808aad19ca07e46ca40ad84f609fc1c78397170e01cc6d792410d1e07444aa80ad00da09ac14c845711460d741aa8ec900c6022c31281970c8a190420c81d3185e1dfa49accdd184a4a9c6cc477f8d1e2a6c54c877f1bc224d25e1cd7907c2360a5c3c08b16162e1c045829908ae09fc13d9055072e0e3c0e8826b06b63cbc451814b04fe09ec1cb829908ae022c82a81d11e5e228c12190971ee92e1e0458b0b049e09fc13d8397071e36bc13f827b014a0e5a045c27b01162e1c76d8c210532115c13f8def04a2086410b8bc31dc63d0439f807111da224c76a865722153b8e60780bd0532115c4514bc384f6067c7a081b1017a09fc01f8fdf03222f0a140cddf05021e7a76dc039048a0aa40388f58984309ec0458b8704fe0e5c6f7825104323b5483f8f41017a308276ac29908ae067c31488e911d937be13d808b170e090c6f782a88de742941b586f309353b4e1d188011f792e1e045827f04f63b547698b871daa09ec045829908ae09fc1c7826b1db6094401c806d10be003276dc26b170e3b54045829908ae091410b88a302952e1e76a81d104f6022c14c845704fe2e1c1218347033e0ab40de80c102be051a76aced504f6489c0454ed5811609fc13d80b91d923b4c1c681d7007e2552769c3891c27384c7ef4ec984fe09ec8d34eb781ea3ff2759c42311510e4e1ad818707253ab626684cb1d7d36c626184c5097e3b2a6bbc80107b1348e67f8c7107c6341a359c6b30d5e172a4aac29908ae0e8c135835b10be027223fc16b0a6d0ac614c84570c5a18a40ca8636811725546d8808b0532115c13f827b006a348c12682171aee065c0c792990562486c23f46018c02071a6bbc29908ae09fc13d8c9d00e2224c476867d072d348e1a3895499cb348c1448cc492ab09ec0cf8db101160a6422b827f006a327463388d9031e006c672824d02a611fc158cd77018a0a7c4aa8479056133966d8827b033e022c64e88f5048e3cac0a98d7708f2254c28f8ce49b63094c1a38db1049e022c14c8457074609fc13d819f18ce3ab40c3819104fa0a7c3ff9119145a010473e4ead874609fc13d80ab071a010413e8e7d053e0d6c3ff91189b63094c1a3827b011609fc0c781b1049e0e8c0cf88f51e8236c4949838d03b20d546bb8e7f8a3e2f2a6bbcd7715f9022e03a808a9cfb35bc144879e9c2716cc5ef408b8116094c13d8def868e067a6dbc6c90d96071a045c27f20fe319c14c845704f6022c1c6835b01363ab26d7c29908ae0a7c1358d529aef0b044a34c459aea33142648d9297af03f42df428786b60e3213fc28704f609fc7e9463188ce0f62145d195054509fe13d82871fa216cc318898b1cfa09fc1458dee8c632f5c13d82871fa201c46338eb30b623d7c31882451e560ab49008db71cfd18c613d8eb3050e3f440388c67007e02ac7af85b117ae18c41d181df04a239f427d8217053e36bc1ed46318486092479582ad0c6213ea5ebc27b050e3f440388c671d6616c47af828b17ae19042338c451aee09146db82ac9aef094495f879e988b090c1248eb697af0a2c13d8287007e3f440388c671d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x409a118c2311b713ff67fe89cea04b392472e4dfb99ce356c1798dfaa0430cd40b484f8a02f42047c95007a4ee195c50cc0f701e6286416e452f8a5e128a62bcc5707213ff654b82b914c51b3e3af86ce9fe30bd470e4fef8cae1a4a69fc19511d215e2300d07d0bba1b4a2fec5fd0c01275669f8934922b24544ea846313a5125624a8b189fdb066c83f817e989b313462988ee9fd31a14369438187022a6a7efc68310fd392672183e11c912f0e1d08bc29fbb44848a54f9b9f3626827edcffd003d3f3e1af91f705c53f1e7608d21099a3c6a7dfc2c3128d2d665ac89e29f7b01548f44fad8e7a1ccc3664c318e8a1cfc331880693e712bc785448d891a30c2479cdc51cb9230e93889f324e223cc4614fab91260ab27d1d145116d3e6e4b782b913093e668ce8053230602e41554f958d662332756ce9919de132c74a4e17a2ce17bc12b4d3f894a34fa6c2cd85060a0bb466f4d859c120bcc6794c699b0a385c1798d088edf1f4c3b791d084ff163413f44859f02121227fc1b109fd057e0e8815e949f31a45274e13898a3ab24c5c29513152d9e1498b6697eb0a4c7094201853e0802330c45f17e9196633086589107174c4414f898eb2461a470d19911c12c260388b0891bf16cc46f45958b861652453cf81114d21d67c08874973f010c5cf43598cbe0d627c3c291244d26e63ac89b8979f02f45e749078746241a7c1c45b20e117d609385f4995304bc6544f81a43a00527b9c3550b6a0a3c2d9905304ed233e10688ce9d8716048974eaf894a44126ecc75b1f851cbe3ac872e9b631174832449d81f21272460c1eb1181066e038819a9b4f0c141838ce885b3059416c47d789761f5a5e3cda71b622f1a6d9c09119c1369e75f8ec5099633ea667cccf05e6369a307c60f1d852d16860801516890cf655d833d15cd020e041808711c91f5e26087d68c1f35d46d98eaf0c1e37625abcb5713c53dc65fd91909ec30b3c75746438022190a764c6571d912c067b08b009edb27941e189e09e733ce41bf851f160d3dae538921f14f13af61988fed10c92e7e5cf874086bb12cc1ae8ebc9ec32a541bf899e9eab2ba41bf8998919b3fb44664f53851e293216cc1df05b20da27a8c0f701391b6636c8b36959b267c54a837115993d1e31b834897cb274c505837f12e90b6613382d906cd15ce2b98a868bff17fc5f24f398a3e268a79bc7070a113ca61488fe124f12d164438b44815b40940569041123122ee28c851f11752dde11e8d9a91cf1aa462e46e596ee1d84741913b11ce397c37288e881bb037406a809c83e307c40e34f25949e2872771c76511cd3b6e45a87fe949f293c51d4ed58ec21c6a764c65501f939f66b78d23060a13ea736c0710eca2c2271ec33f14710d661ac82dc96ab2d541144a5786f228aa523ca470a32147452b4e1b899a12e47364df182ca22f26f7cc0d16e640ca22cc459072d346e68d8a389bab29746ea4227841a089c467c0cd119d37568bc8886948f291c28f8a449b57258c8b3916b07a9365e31e8f7718a514a62948af494a3150c528408b806a022c0144d7f82d614ca4b8d15f12e13546634898886eb0dd44c44d3fa08a007a695c36902ca196c1b24cf987422194014809d01ee0cd2672c54b0a9225ea609cf250a3e36aa0eecc1319ca07747604ce5a0de0f94753449989323dca50cc39f013927664ec8a18993b077c4748716937b00f4475453d8a7a26f2345c5b10b7a1a2a63bcf011dca0f9c65a4ad795ae231263acc751afe361c1f48c7698f3217c01480eb029131d663c83f107ca31d24d2cc9d132a0ddc4d24b158eca1b343a487650d9a491439e89109433286458a8a9899bb08840144c9d87020dd45694c6986f60df44d24c55868e094a610d10f15312fee6ea8c550602344a5c9c153072d2d9e1aa82dd0b862f7a5afc75b205e458a5a6c503038d2d1630285ca9647021c13b4ad7807a052a4dcc75b0ea62d7a3ebcdb11a55149e4d189890676264a221c2a1049509fe3eb854d0a7e26e2105c4730885067e6a88f8a81b71cf45a2408b90be38f2038c071011609ec9448071011643046cb407180e2022c13f827b169a2c8c01a86411d0601b40cf80db1a7e2fec5b340db802a01fc293885f01b5067e13d827f00e22d3459180350492082c72f819f1726024c56b4b93972633e206dc46701b52d9e5918b4d011609ec0cf8b6697f70d1c059c24d00a602ca5b3cdf10a3e19145b347af8a9a1eba059c24d15061d240594b4d80e2022c13d807505452d1630286b2964701d403846218e7a1812140c6a70459036e8f387ee80e309ec06d8b23002a190403887610c7e067c310861f11d209c62128bd880e3036c13f827b168a09c43b2863f00e23f7a138cb4501b61904591808b04f64a2413882511ebe2d346288280969b09ec5a642719646022c06d827b033e18fc9448733168a190413f838f1ebe30845fd828108ce0d041384c2184f62d145a6c27f0116262e4c585b31fbd2d160458b2304f6036c9448641049e119c95f84231cf92ca67c591189647430406d4ad78c7e1d841cb487396463df23a8c1b507b5157e01080c6856b244c34885b10d6d09f65aa822484e309c47ac800f00262b5c1ec42718b6216d45a683d882a3003c00c91071eb1036e13f8271201209fc13881c1007e21cc045920304f6) (ReplayFast.packedGroup 6 0x3a1a678ccf11ace0c2c74f4a9f99de2a7c6b24d139ed2111c31583da9a17344c26584b11a15421e0ec835c9d6b3d3438f8eb481873d748b380c29e7b23e44038f689dff12b42628e929de73cf401449dd93ba2c12778cd131de212e4687440b950e2a4c540840b1521344e6898ef309663bfa782cd1f1e2e12e4782507f88ee3da2738c0ef1af5089614f822499d742941c842a1842e0a8245bc217116d27de95f8f5d1f891e4645b822c8efb0d5c1c8431986323a5a2ecc77d0b7a1e420a7c9f70bb2053a167ce71059e359a559c8f9089524e6675830b1ce924de49b893908be2aca49bc46108ba24da83dc39f05b541de1308a0e9ec33d846c35075805223e496c507199fe41be1798e0e8bcf179c8e9506d91f210342234597892e41ec79582728b17162c2cb506b8ae63b426d5cbe323ad32c657a8daa89cf139c65884a2a0cf3c0c76783ed196d4196966894c97c7417c5f14c199832030406283d6a0af21d48528a0ea0a7085c0af5043996608e46e34be3a0864afc2d88be2990f326417a8c868cbf0b6c32f836899db01640634cb1a56e13c225accb1096a329a672cd811ffe146c1424cdb99da0c141768cda96c333944b84ad790ea451c507c5bf054d0a8615088b694132b5c5b04979842e00a24b9ca0f141215344bc495583b225522afcf8d11d6157c08f452d92e614b23c3ce6f0f0e0c32823c3451e99028e04880a303a2228c5164fc5a2323df48eb4ac7849e0d048eb48fb951e2b1c1b889988187111c22280c311f50b5e7e291ef13ba0b0c16b5043a0be4afc43a927d054d35d602191df10f119766ba85730cba02b2820c215049d2f5e15381b9037a2f5a810c20d01993ea615882a890f30aa443a82a70e8a1cfc2df80ef10f12ede5db8d9e9ea30ac42df8f409e1f3f9c3a481f09d9740842bac5751d620fbc6514ec5873e15ca1b9c37f06e53306507837f12f1257e26b8fe68bff0bbc66045738ae617fc4af4eb5a2ce08947888057089915ce2b9895e92db001c7d284e886e70dcc4b64b6386fe27ba48ec45f08ba24724dcc9b90eae1d745b148f9817e23e272cc057089538f66b9916f02ca49da235c73708d535ee90883488a0b14146578b6f8db222ec28e8b478a222d1a5a6cc0918920fbc5b7457587e20fac64a452da5ce14b45a68574954344c47a5865f22a127de2ec8d7a8aeb25cc6c844938aea124a4f9ce591ce515d62ba89f3098e2a824f9c57513e63b124b8c97113ed270e58d8f7d069107c609585090e6a07c232ecb85135e1972249d22309263b2c2548f0e8cbb0d941b1865d1ecd26de4e18543136d07c639e874503e1389e7a582df024a051a705ccc90612367a702ce051c160bc47d44e0b9c4e0bb46cc4e059d32381417a8d649b1b1cf43a2874903e1286650c82de8db322ec36c4aa189623ad214ecaa1053a36341848cc09a8338f44e44b07996e350476749fba432407a404c9fb10122a623d4c7a9160d2b9e5478abb06762b9a4bac54f12e91616128858483a7074c54a4cd78eb61af24e6c9cd06060bac66b49cd99ee0ba470548d391a627347a8503b836a027446380bf00511ace3598876a06b028c048900190be40027a8c8d31ea140be009922aa05707bc807501b8d521b527fdce43249e322a698cd3112613d5e353902a9cc710940cc46ff9eae39ac37f8e629e7331bc2668cb09d770c1c723430d861a243266ac6e907192d4e178830919a92b5e2a38b528ee315343b845858b0a44ec3208ebb1e7244646574585a43244ec75d820d019a3f642c2913b1506190475d8f39182516163b481d90b0a2b5a79ccc51223d3aee89d8a8310ee276471f8e5c9ca71a0434485ca9c7f390c1f78c8a874b0e9471f4d7d955a3ce4580433d867a27e26abc6251f45275e6a482eb1af9274e6fa8d5705ea391a4e6c2670b9525ae4e989d712d61f344e64269810209a43024df78c4a238268dcd1b13912b5e4678b5492c74afc4b149fd9ca637da328c04511d50aae155814b032227f2155c14b05561b4c3288ffb024a27f4596886293fb19440eb81df10fb023c56b465190fa296a155c87d13fa296c43e91f915fe19447fd812905563aea4fec87d2036296a43ec14b15fe430443e9061251127d64fa89fd0a2227da4fac5130a3227d280dc1e902963fec01e807f10bd21f60f4803d00fe46ec42f887c95ff06c480d433d867a146428e8afe9c7b38f450e49639dbe0f544b185eb06650abe31782aea0571aa41ed50219dee32b41f68ec09eab43044da8630855f03141574f51a1c6172a1afc35f02dd38ce1838e329ca7394c17a8d5892bb151c4ae4e218d522a0a6aac0f706d1338e6718d549c1b201c222453d8a8a152429e4ad193462b441bc8b069aeb3d5454740e781ca039c7104cfb99f635d41798e0c9c47388c68f82f31b25315e8bd8c568faf1f5c5e34e1d9d822dd46ca4e039c3a0bcc6c44cf99d2e0fac739484d909a33e2676ce0305e633b214ec30705392a865508d62963b3e4c2074ab586460d5c04e484d8042408404e440f909a103a558cd851ad10f7631783dc8b43109c2d0452f89e214bc276489580e22252545d0c102fe066c58e4919831e061c04e40db8e8a036a457c5b120ad225622b8895057222ba1aec0f31ea102b6056891909960d724c7c7670ec61a3a471cab1156a263c545815911c6)) (q (ReplayFast.packedGroup 6 0x28ac1b8897e8b2b1cd439e90f109c61c5a1adc147025216547134165871a0d6c0b2816906ae33744904897837606e41ae927686df0dbc1ba40e78142039a32fc85f11420522073d0c101ce197c03a889500d2225c04788a0912f430403a806f03ae023c0a4889510bd21763a4873b0e9a1d0c4824087874230341ae8086846708cc73046b1935a48043588fe68cbf075c0738eb3029917fe32f85fe81cf027c073811d022e075c0a0842301be22d40ef81e9016a02dc56990850142116232fc84d07d2197a2ffcf1b0bfe36521afc39f03d60d5c45a86da810f021c1af484d991232da32fcd831dce0bd470a464b9e3617fe17a8e248b5343047d7817e8a63197c713448f996e31c41858c7a81cf075c073909924ad0fde3749158862b02741ae8b5a81cf109c073425b80ea460c8058f99120e16ec59140e784b6077c03a83f701ce13ac09d8349236a0c5429885ff091d14c603a806f03ae122c63088b5117a1ffc0b4808717c6485a247c0e709d6077c24780751fae14c4207820b186a16a212dc25b00ea0fdc07384eb00de04ec1a491b5062a17fc244848b0c9614a457a890703ce22f404681690719192e0eb81eb05c20d5c76d45ff83ae15a437b80751fae039c27584a50a6217fc5568f1b1a4236543258e248bff14c461745a99fae3c4c7148aac8a6307ac2478b8887ef039c275813b07ee077c03481d72346123c068808f1a7214c407a816e891f075c247885d117914c606881ef01150fde0738fad22b2096e050839681cf027c07342339b3608cc6e340e784b61394073820b03ae0524094812b024a052c03a91a124ee27646fd8aad1cb9096e27280e70296075c0a48129024a01bc342927704b6077c047885e84b73fac03781b7072e0e441b581e904ca217a073c09f01ce13940eb83f7068e19fc1a28fd70b5201a412d853103be0344050808f149e022c16e8ab088df336c6a585ff1ac5096e2d4806902760fdc1a384df2532136458d834501ce075c860846f1a02096c61a842301a210740478d130116114c6b2425b89be13648bd913504b51dee0b48df08b53139429881df0b5114c668083f688df11bc44b425b89b213948ed81d710ba096c45e43f789ca14c407385db0d1a1b1c26f84d909ca082c1fb45c98252051a1fbcfd72182176c34686530b9226ac19b8665076e1dec031806900de32941fb8aad1c521ed64dd8b4f0a2e2d244d88b3c87ef3c4c4dd83f71796185a1fbc3f704fd1dee2ed868d0b9216a2073c09f09ca039c298c075213214c22d4c1d70082391a298c07503ae495a073cfd70d0a14c407381d70ad213642728349138604a40a3806900de16a405089b28b530d248608a95179607ac1908325109a02e45df453189be136437382d1883a14c2073c1d70ad21a0434284df09b2139425283bd0bb6075c2d4813b0e7201a403a834913860c5463e87b5155a34847838d951c4a039c555877b05a11ed63da8e2898fb0d240f58321064a0344426c3a110990fde22e83f70d851ed673f87b5179516a62ed81d721323f8c0a38c0d024a049c16f8349045e38cc05085a91d1a388c68f8d931e2a039c63e4e8d83ae45fc4d9c071252d16a60eb89b30b52391e0478a2c9367075c05085db028e04940938e3300e2391a3dac7b50a8226ca723c1d722fe4a5c5e54e3383ca222c7ac4e07837a03f447c4821904224c2702c03f04112bee3ab85988f5f1ebc57d4df58042122c79b43fb98c20fea6d3c0711471359e10a8f2a9abf38147a581789773066c15183a3038d2ebe8578baf17710e06527838091ab005401488d50155196e83d865a9ab33b4c1564b6180f6031a589ce4705ea37d2505c57d0b02160c589455b8ab61dd24bacb6112ea282a6aac2b714f12dde5bb8cb2826723a446881329aa3233c1164d259ab22a52368cc8f047236b21d3c363074e1b42496c8cb1259345e67b89df1531208641089ce8107020c4504cef853e3a3225cce991d1e12e46774ac99ace381c1738e349337266c1b88ac899c70b4c77948d591aa03f264ec2f91d7528fe51f895a8cf71bf433d431f9b1a0c7a5afd14917012d6e0438fce89333e047d540f9a08a03e21bec37d240d059e0b38498844b015c11249b98b1a26e224ac767203504be0978494840306e41004b218b823b8a46fcf8111bd2b4e0f58d1682171d5c08546f98ea61be2045c39f01150ad639a82b4947f0a547944a3d807a2c8233dc5cf0cf528261cd8ec2938f1bdc75749c1a32638da4dbc51b246126a63af8c9c8de7147c5af40f981f21bca29ec9a90a7a26da4ddca091382271c29f89ba924b28fc824892508b628f21b7c37b06de26521c0cf25070235421bec36f06fa2b4a504ca090a9a15045ad4ccd85be355416e438187023c9265ec19b192d03de16f82dd01ee3fda1baca8706ea2872466d14504421d144664cbb857624f25c0ccbb170233346928cbc999b0bf417d8ccc9977338c6d38d5f061232ea6c6c7351b1935660e7893093bf356478482fd0602358a1b9c37313be0dc44bd4cf79dee33dc7284d599e1238cc6ac4cf78d763c0a1e2c1cf07892e0617f82f9060233da4e6c9cd1f750b6616f82d905b914b63a28b8089af135c29650898ae633167458a98959705640ab8aca953f010c4754179953e05e49548cc49d0f3a5c1f88c8e955f0acc5574d658ae6) (q (ReplayFast.packedGroup 6 0x1b6610680cd03ce3f7a0d1c861101e1f9c0d146bfa5321c4c369467983b22ed2324c2cd17910976347870d04b9179640990268baf119490540dd81ba0e5a0fac5d703ea1e5c4218679235a192470c45e39812067408845cf9e8a390472b84a91cb517364ba89708b5300640088077805a01da2cfc191007a01fc149802d015506be2a98487035e167c39e92668b47071c1928a528b2b1444578458b83d2217c13b82750b7e290a2c4d1d71cb208b2255c013003601da24fc04f018d114e1f7845288e706e4703446d879a0c7a229c3e1193505360a68c7a87cf3cac317858886eb3b9c1f48cb686df459c658435b8aee1c721a5c36723c10cf62fb809a84b73eb472a4207927235820edc5b10b6a3092045c99d0115075e77383e7196d05fe6858ef082db2d9c6d54165852636aa0a6c3e91b0503761498cea81ab13ac21084ec81a30dbc45a8374816f295c51d409f9ea60e5a03ac1830c8d00b604f802c80df125c81240678a3a2a62016c06703ae02dc39d85a318920e8401680d100ea01bc8d5833d17b501be068807500de02dc016814101aa468c8cf91af0421035603381d7016e1cec2d18c49005a028406e40d180ce3a7405b40b98e521afa05bc0d500de00b40eb80b701a223aa05bc0d5014201d405c802d03ae05240958129029a46bc05b40b981aa05b414c84570276241c3bd80b9014201d47db814100de019c01690c1248e012424f825b06420efc21381650bb6076c617845282db03540508206829b019c0b680d5829a019c0eb80d4829b02840a681d700ce16a20a6c0a100ce00b40a6817f2372109c2ed871d07020a1e7438e8882ff019c765414d9306028401681d702fe0a1c0a68139137a241c100898b049d05fe016814d1e4e03bc0768458829b019c0eb88a9028d0356454814c80cf430403383a3014203540508067074643040bf806703ae06fc0a680a1189200b41a3847301bb01c452340d580ea05fa05bc6d300e2290468d8e5c811b2764812406781b2023405082ab03ae019a047c6d318ba1a4a046c423016e0234047813b01ba05040eb834b03be1dec03880d5221a0d6a06acfb70282035401683490956291c520846d242e36ec63044ab9b2a3a5c5158d2086b7430444a88bc86970a1c1ad41d590020f6a069c3ef18f5026641d8e26811f034c01681d7137a02dc04681d7028e430444a808e811b036405b802d03ae4304069808d013226f4516917f1fc617047c087510695040e2558c90816f108c23981d7005a034c4de810300ea260c0ea917f158e0d1c05b41d5937a3f8c8bf81e512b63f4401f85b5145a389c75b807f003e11641b181d51da1040e03a81d7028e049c0928103111515be65788bb0db23aa45a344699bae395219cca8f06722aea1a5cb591f360d2c7fe43f78dfa0ec62fc809a872715cc27d435f85fa0b94708435ba1823fb21a5c1071a450c3e6f38a5f144d0ad60f3805f0051097615a81c684171c5466a871c83c30ce451440e78b6215ba045d0c7133d01ae32b80f6805b027c016406985ee3a8a016c0e7005a03640b6402d814201a4860889500d2022c0eb802d02520e840f7806b1141022e034802d03ae04a48bf83a101ce2a2c88c8fd32182307c038819b02fe034c1c98f41050e39f450e406ba1822a2c110817e80d300b409481d7074207bc1a083b103c2228410d8250805b028403580d100de01a401681df03ae097403f808b10be082a12ec06b00ea3e64545420b84b63e7a0b6c075009101ae050806a823b094488c84fa81bf32d411c8dc8816b38f47f0868c8137173c5fe406b805a077c0eb887d00d600b407383491da217941c0408f811e026c42f406b805a01ac4ad80e703ae02d48bf859501930e0476840b581ce075c05a406b841601ac1a3802d01921d2462489b31fce13742ca8ec517d103260358139068e00b40ef80e703ae07bc45080c9045e1294127805f23da13746b7879f1da219ec58340c992be02de4d98cae80d70d1c01680e703ae45fc105806a816b00fc7ac85b1016a2b6460f40b5807e3d642d8895b08d248bc1ea838109f501ae19b824f2232307c73e844f00e22a645108a2312fa286c351924c805b00b403a80d901ce0122016c0a1005a0aac0eb802d00cf0c3c43e4049892e0772016c0a1005a06e405a80b70092047438289b11141012601681c3037a075c068917f0372162c06980e7183d00b60168075072e15c4024402d811e075c01680df084a01261a48397071a2cb41fb402d86b6045c08e80e7094a075c1178397071a178c37b834b0c8e0a1c03581e521ca00a406f804908321734064807102da00b46418cb504ba327a016c02d07721dcc033416d80e217343d18eab04ba376a035c35b072e15c4035816d03ae178c32382871b56093a12ec25d170505b688f91ed09ba408a035c35b071a075c2f1864702da0e5c2b880e700d6256c87285b509cd01ae1ad838d023a075c2f18647050e045c1af83970dd20d1c105813901ce037c20c895f049e079c014806b043e2ac465785ff15590d6e1c6839701ce075c7f1835b24de07a404d8a2c958f30645634ab19ca609cc302495fa232093a2cac59512be1c72555d1d32049081e03a820694570c141ba445388a60dd4744452d8a5a21da381cc1b0e0526c60f48458924336145a88ab0917b1dec12d8a8a916b) (ReplayFast.packedGroup 6 0x44ec3208291052a090c1a08f4b0a623e942de81b90a1234dc03040b585220a540f680ff0a4a39bc05a82cb01de03ac19b8249068e0d0409f8fff04e60af489880070a623e94550832514a63f9c91792c120ca1e1c303866f0f720c4a075c0b50a4a03ac0dfc03d00da025456940eb81de14940ff8291052a005401e8fd901d60b8416d8193812a1d2a075c3690de21bb47a540b581d602d40c9852503fe0a4414a81bf083a00540f889b1237e1c7437f906483e3036c85441bf81d602d405481930a4a07fc1488525007a06fc20c80950a4a00541d089b1204a36ac128806d11ba22842e7828481d702d405481930a4a07fc1488295002a4a643698feb243646fc0df84190c0a02544688c5d0f0e03aa0dfc015022200f476581dd00da04f404a8429111231e4220855e81d741946c08525002a03fc22784190846350c075417593424b3c48640eb807a3b4403688dd114235fc29e8e9a816b02a40c980b51b024a6400a80eb0f0e4b1c2928249052a108c76840eb852a1d8c216881c816b149419b80a9032607fc148829503da044401e80ff02720d1c1a0813f1ffe07bc0ba831d11d603ac32380b51ae61c740b784dd09ca1f3c20c81f0816b0af47ff8e6f20ca1e1c0df866f016a3a8a0bace6f02ea41943c3866f06261ef43c489a10a9a05f20bac58d1ae61c7492a866506261ef43c489a1159e15640ba431d8b1a149401e8295032602a41a082bd068e3ffc14881b906c607fc07f81bf21e21c7418e8691050a047c6728167133a3c4a18ec525068e09cc121807b036206e40ff8291002a044445081b50be2394c27286e303e2106430241bf9cde41943c3831d1e62350c4ca41938a4a07fc1488295002a00f40c981bb037e2bb4271802100360e9c212835e8743036c75e435f850a00541af92c10a22470c92a8e9686bf2c6c43341f1874214920dfc5250376109c0c98e6f05220a5400a803d037e3e341d3842503e20d7c1d0c2491d950d7e79d83a106be495431c8e44874338c470082eb1ce907c629288db1cde0a147ff8673149607c474984a91d3107c673782851ffe19cc3c39255211e18e46728efa837f064c14a81bf245e1e1a0dfc295052214940ff85670376107c7378111037e07c4917906483e314941398fff002a19bc74c82f1025607c43108508837f149421382950da60924768411182221cec0d992c4822304447418797037e1d241d181bb189214248d182f1805a360496085151ffd06ee07891f2822304440c8879710b904463cb811118b60bc40dd80710b4230242f184c1189104461d18e83037630242d082f102221cec3cb87430e3200b40388d8120ca15240ce42f18376120c74187970e860e7c39d83a10746116438c802d05460af46c090651cde0bc42a6874d01523b14324890a85e3316c5e982f117cd1d361cf83a30a9a1d345618bf10df62fba3a6c0a9259d11660dd8483052a11621a6c34d14c1168611785379d060e8c0e1c02d0a4906ee0168e830746149439d81b30a6e31240e187970e8606ec3a4803d0b423d6c5b785b5083a109c8f845a1989206fc3a1874d0e7606ec3a484db09c2142438a853502363b1448287b517cd070e1a38797234a070c39d81b30a6f108c2d041c394ae1d0c3a681c303761d248dc8423189210742138b6f0a6e3da485f4a579d0606fc3a483a309b63124284802d18c51e5e3a6873b0c7e1e5c52b8b6b005a0e841d191ab13622f6a52bd1bf16991e5e1d18797005a2946741852488b346ec0dd819108b11e5e10681410f2d0836066820d04991bfe37f8e3b1c6a1bec71c466b8cd6294452c4a53873e06b40dc8161153d1bc61b186f105aa172c521c21d0d6524e61fd904491b70d1c369437786fa2a6c37b920906ee2a1a04cc1d11272026452181488bd31d9489d86cc8147137c575409981320d1c01681d102c20e7c5c3409983a224e488680a3013217a2051c0a303a224e4886843f14be295c093834714a622e41158c7e814724e40518347005a296c7d68a5f14ae24e41a381d1221a05841cf876511b631fa52fc9390146489252bc93901460d1c03889c8814710fc093802d002a028a529c02d002a286a521c02d002a1a5249cc02d022a046449c83470272290c2df80a9251124e608c811502c20e7c0e8888d1272294c0e8839f02c2045408c888d1e7e1b4c7f58fe5109d294e0e8839f02c2045408c807f111b00b400a888d11891a9600386a4949300b41a38a5a894305ac2504a2b97022a623d7cc171fed196e3d791c6893700b4250849b202212ac8bf43258e6a0c9432d4849a1fe2122120ce370482323a513c1dd24023b2a2c4d11922961622511c1b1144306f40a44a1b82361a5421f443388662dba4dec0712566369a4d8cfff1d7239ba4c5c02d2495260e029897d806a01da4bac05300ed25c60168115205d257e2118640927301ec4724907996e3b3c1f78f1a917b25bc1bf89ce91771d8452d4867a2121a4443386551e6d22d65a98dff19d122a6543909b1525225614f8296911704548d440178e6a005a19cc33913c5220e33e85a4903b1c7438d80e70bba1b8a1dcc81d077121f600288829087459423c483b8a16141c39a873d0a6e2922409c03702911e8e6ad86bb1b3d1e5e810824e8ef701b4451477387023a2a3a8c5b50b624762382cfa522f644d2145c19b0515)))) (q (q (ReplayFast.packedGroup 6 0x264a32ec4fd1bee2d5a324cbc71c261f5c2648f16897f3ab426284bf1d3d191e5628d1081731c8405c462b807625d2310c02d1745181e00d801300ed178e0888a3c8b9f077c3d745c1802637d22d0c111113d162e088874e864b1d14192456f824a222a2a4c1ad112d14c602b8cee878b00b41e2452d86da1972085c45f0215149e30b88e289f700d483644e783be234a269c39f1a5512d653e84b4891b0444815445991d24562140c7670daa22ac140441783b23dfa208d219218200543b087150d0216921efc19d19f50f5602284db20b1075e0eb8f0287a322f44f743a78a12141c2f583d8874300d41a38076872712947ed41bf86163b3a05fc957077d02ee31580bb1eba34d431580bb1eba02fc3208524817f19043158f69017e11141e683d101763d741ea83c10bde17ac1d381b10b7a16c41c9824f0282318c73781bf050a1a441df89d4837f318c2de85b1037e1994346856914ce0e820dfce6f1ffe318c2de893502f206fc1c3906514ce255c33783a0872709241c943d58c563da405d84450bde06f40d8824d00c205221d3c1b10b8216f41a3824d18ba1b4c444927887434b046c08fff057a26c45d7439384a20e4c1a38c628727470c0fe85c105220a540548e970f0e1ebc92a435f8cd23c12194d1ed09a6462218ec4190c810c4e14c8fc484ff00ec03b4257851201da110c4170e3d082e1738e2e83e31da41ef41bf86820b720ddc24d119e2cca0c9c57304be39ba075c27f137d03062a6895c816b00a40da8707189e20ea030c06121ca16cc05a8f8700fe00f44b8858a816b03040308fd3002a02d4064c0930ef502d6060809300c2062c0c080b51ebe005408888a3036a32ba060c0b500c243942da85b11fa63d7c8738015022200f473c902f201e26d408f807b01021b6c47280c1019203ac92f81930da60e5c1c08e951d1626ea064c03d00c23d7c088900f1cf201ec47281be816b018487285b50b623f4c7af90e7002a044401e80b51cf240bc80789b5023e01ec04086db11ca1b4c06080c9037610944d991ed025614241ec874525b503268738f5f21ca16d40648193841648bc81187330ec20e3442791b3054503261cb80c881d73d7c214801509ce0f6c23f87330e7e18fc20884788183159c8be82c509ce1ccc23f40b58126062c0c080611fa6044401e8971111a054c1a389bc80c3018405a80eb023a0304124824303fe0a4414a8d750552064c21381bf884a3b2a0c9d00d02d30d1c34740eb823a030412180ea8183025403080b5023a0a4400a803d02d203040dc80ed12f20a9a0b4c015023a018405a829120be07fc14a803d036204f40ec82a71e82229c10b87450e7e18a490d88a100522b4c0788f0f0cc64134347900d084e15ba060c015023a018405a8169007a217c148815520be07fc14a8111013a16fc077811701822f8c0c98245043200548e481bf183e15cc21284790dc61c6c4c7871c83270a4408e8061016a00f400a885f022202745f182950b7e03bc060811702d2055482f81ff01fe21e41548ad724361a3c8068bb50a7610942b0895316de393c06b81d30326074c293895315962fe20c9d2550eba118c2938acb10d505a608881810316024445181b50be904761488295022200f408e8fc1028204e409f8fd70b6207bc0b48a3d0372064c1a281f1015221a43a8805706522d5407883631fce095c1c98bb50add07c608e8193068a044409f813902d228f40308291007a02d415485bf0e8a39c20c9c111023a04fc09c8169147a3f042d8905b05222be40c98f470551064e03080b482d30474148803d022e05a407590511ea20d22075c03d022e018414880ea82d300f408b8061052203ac08e8111027e04e40f780151142018411080b4823b01841488295007a04740778b9f1c0a16d416f816906d21cfc7d180b482d3064c08e803d01de2e7c70285b505be01840b4888f0169064e08e803d01de0a4470285b505be018429680b4823b416c369811c81830e9c0608848823b047414a905b00c20a447ec8aff06c602d46238f411d1602a489e82d6823b2e8c0308291007a12ac075ca0f016901861488295007a01840c98641243244ec1b2811d20b6397c80f80a908e210940758ba32496447c0f889c11d1625cc3098f1283e347bc56892a30a3e23ca08ec1ff0c82064c0308291052a00540548095084611c420c842508ce04740f888a100da087c12841f1852a0a44030819301521904211842508ce48641b28ed50ae644ec8548111007a06fc09e8ba31f4e157a0dfc2511b5613ea08ed21906ca3b542b9913b007a2d140df811d15061a3a08ec57311421b1c036811c837f486476a913b1cbe198c078811f00523a2c363848d00da2a644dd83d503e238d20c9c14101d70a54030829124320d9432080a9084a108c76a906a80c30a4401e80ef032603ac7e08751141e01820c9c291052a00f40c981bf0c8202a4212905b173e3f5c7028b9724962e142da83fb09cd064e7ec829501de0a4401e921906d20b8416d8193173d07c608e82fd160d018690c864101de0a4414a8015022200f409c813f028207bc01480eb20b63f044108b9f1fae407c2da8751170a45441b48f4b03720d14853842500c20f044838ed1061a2c040f88cc11376410a0f8c66f0cc22d8c4bd40eb807a00540778139022204fc0f780290282) (ReplayFast.packedGroup 6 0x41cc21f402f805e07ea46cc02d11ee1da482a80c68e0f00b400a807300da1c1a229ccaf08a63a9c1f48c948b2b2b9c28e859482232434088893089fb00b427e46098c122a0a409c12b03a21c1c4098fb091af174c84181f68edb1d8c82e44b183363d04151435f89620d7c3b68d2e90930864424435182ae0d42469c97f0396247a258c35f1e0a34bc2588d14918f2a3454b8a8124da2a421acc32106b1127666480311af10336066849c917b033469e48b7819a34ea05ac0cd01692236066888c84bb033412e45a3819a168a0eac0cd03a90f9e06683e680eb033403a4651819a194218ac0cd0629020e066808289af033426b455f819a157a44fc0cd20750d76066835c90ff033448c45fd819a17f2400c0cd18f11ffe0668d768fdf03346db427d819a09f23c7c0cd118d06d606681b48db7033440045a1819a1fba0c2c0cd03091626066898c83df03340f74579819a244a2a2c0cd122114f6066890e8a6303344784527819a23aa1a5c0cd0ffd0b8e06688e481eb033407a42cf819a1e3a12bc0cd10fd08ce06686da838f03340e3409d819a0272115d13f090e3ed2112c68f025f14f4097803d172e08ac1498291005a0894129813d00da3fac2d085310465089629e812f007a2e5c115812f044a0a4c12b8feb0465095e097853d1f1908ce01e807f03d200a40768a110695089629e812f04560a4c148825f0dea1d1c825823300de308c1128053027a1682119c0ff005a47bc119841f084a3d749058bdd118625dc5038d43141908ce94c85cd1d3504be0a5807f03d200d442f852b04560a4414982e3142222e4347904b0a7a07a4097825f129e2ccc69f8275201608cc1e88e9a825f08ac149868f05c60a4450881e900fe00d442f853d04aa47842b991af1172412c01a8149243606b40d8825711b20ab411780fd08f60b3c2bc8425025e162451342cf8a8a09d45648e95059e14642934545825e474c18c42e38d1e08ac148802d05c6097c2a282d3095622e45994545806a01fc0f4802900a61e8493b42e38cae00d4347807f03d2151401482e300a61e822a2c68f005a12ac50891c523fe4782298c0c50a6114f6054822a8a6303340dc8531049a23c213ac53d1672151459a854d165d08ae016807f0d1e22e45088b270f7a2f7c13a8099213e26d48a08c0f04a608ac0cd82ac898f1324263489b820e19cc697489785ce0bfc66f41678042442434881670825222e1808d2e90d70dc46794867923a246c2308a0681ef03dc6b9485d94923172424d29f093120ee01682a28f7b0d143558a830f7920761cb8099071d02de4d280b68f7b00b452d91ff05451ee6203871e8f5f0d1445540b7816e25fa37ec0110df91c1e06681d11a391bf601090768da3076444445f9916e23821d8c01305a63af21b1c03b131508e62b98363070108c63718604823b00b400a8db280df0334117809b005a01bc0a081430462013c11c811d16863b3c01c87390b6a1b442fc882105ee0c2470783b11ce517e601c802d0bf11b46027822f013601bc08e8ec1028208e41188ecf098a2d0c01c8143005a03347678df309fa149417b830909da383c7398f931f4a03ec2df8ab48bf312ac6fb43f7805a208208ec423045e026c0378ed91f96125c08e83e525210ec65b988f0847308bc67f8fd7250908de26084c31a5d013e117809b00de050424b804f1a0e0f84690404f846208bc038804f1f963c6478d903f11363a5c1fb8dea809f026c01a83b7046208bc24b802d07c201dc773811d009e40fc44d8319054e0c244104231845e026c24b806f16d604747e5823107c22d0a118c06f01362dac1178497023a3f2c1f28423252104761188d8280df08bc4948fd7023a08dc117806f01350476117809b092e36a46da8db907c2371206fc8d7246d026e04d8c7f045e037c11c8fd71b69037e63f822f1fae325204dcc7f045e026c08e86d101be1c1c638411d98fe08bc81f40df813601c463f822f007e037c8cf8dcb11361bf41d88c82813701c463f822f047200fc81f8dad1b9208148cf889b1b96369437e85f9023a026c66847a383d200a41328f588f2f221c8ca4789805a39ba3bdc0ef15d91d3e2c285248e9b0a0c8e644c7898e34ba3a5ced7124d1d2617c82e505f632e20a2c06d02891d0e12f90568e7700b45ab47238e46113c4ab846115c91c8e22789570a6f00b44a04483805a0a121b1c25f06c606e442443a3819a421a1cfc7a31b290d3610b8a0e841b067c15a41b3882a1132066c02d07462944066820d005a0e8c1a38c491d0640e2066c20d005a033439d81b30e920e8c29b834718923a0c7ff8c630a3e3f9c8ee8d80841b00b41d18a51041a03341a68e830906472401683a30e761d2416286d51b020e7c7ff4483868e00b41d18fff019a472401683a30e760b146c0839f8a3e31221a6cfd7019904461b8893c819b03340888bc4842300b423c41118222248a066c111042203341cf83a317d22e3414d848317aa0bbc1a6459d80da01cc0144383805a26c2108c071019a0e7c1d1848317aa04441c18211178a0a5414d859d1429028e32b80a28e43363479b471989b21c8a38ac02d00c11c1e8f1811d805a047237fc57122111bc628a91128cd3386c80e435f86be19a426584b31e151276016924b093a23c2376ca7b13de0adc4a64663933e25bc48689a3085e)) (q (ReplayFast.packedGroup 6 0x1c445f1871f20aa11e20f0c65705c212ac00d874f038b233c11440c78cae0b740638b0b06821b9413990ee818f059c32b82e105ba006c01081c1038a0cac10a80e703c2119406383a283c307ac23c88c904e507161a0824c82cf01d432b82e1205e0a4c16e871103d6059c2ed841d01b6039c0d38887038a0d0436a8272838b176c0d3852482cf070403a865705c240bc149871308521c4479180211b2e195c17080210e263c8c16e87110e1a07ac12e81e104d6059c0e288c911dd071632b82dd0e221c3413981c501cd059e0108413189a16cc0b3426b82aa0f9c62985a284bb006c255825d20be149212ec7ff183d078632b82e100421c4c79182dd0e221c340f5868903c2201c2048bc283c3104c62985fd038b168c195824c8357430400a8886834f0a6422b889282c71a540a4407580ea058a0ccd0152026061e6fc870682bf04e40af400980121be20aec0091065039e388870d038d01d60ae81d101ce061c03a80a912b6066438885790e1a071c0d3809d0712064401690ef035642640e881ef068247141a38191002a091c039806d00522354245910917be325a0d5c0750e2215e438681c707120d041a380a9005a097435b86890b76212415141a7868e0d0409d812b0d6e17b4127419981ce06440e88a21038a039e2bb90f10332403487781810232045408d80750152256c0e8885d01ce069c1a080d9015a16fc29e41a7911a094c09b81ee833315dc0e88df920261c1c0a3415d8152066a056c24f027605046fc8707049d01d691f802d00ea06ac151407580ea06ac056407583a215dc03a8163071621b423585f902ba35b2056c57700ea058c016801517b202b41548f41042e06f400640ad82c601d42bb81990e3a07447fa856503222f7c2d985c31fa202b45cd84a3049a3d2407a40ad805a01d42bb81990e3a06445ef826f034e0f1c05681a8834f00540208ce0833307442bb802d002a0584879838904d6069c0cc8f2f1145069e3748b9c832f41346ac417f8e96117c2308a5480eb01d4016815303560d6c1c58389032e07840d38f9300e20a8c062892509d606a4056842302fd069e0f0835b071606ac0d38075005a054c03882a3252a03144928479187507861ad81c5805a005434a887e834f069c0d5c761238218fa0d3c35b071215dc5ec816304862fd4154888080eb0d6c0c6857717b248fc0168115023201d42df90ef054506866a08a1d0f7a07844e44163815200b452d88bb1611044e3eb8bc70c92131c68f40e9874e0f5a06cc139027e178a05ac7650d06430400a888280172ca46d54009989620c4004800b098600c420c8c2d038a317a005cc0b0012108c21388190b0610740d087f70f7e0f243d284b28013002c089800b016a062c004802103560ee44a880e88013062c01e83b9005a04f40ec813f002a002401480f1237e03a2004c3b9237e002402f83b9106a03a42c2865509ba36441e78478816b002c004802d002a036405a8181036a228a05ac00b005a005401e80d910be018400483b9091a09ec1a581ab106a2e840748419075a195426e8d911e9e03c40d38bf71eca304405a80291072174c7b783cf02c503a61a5803d106a2ffc1d687ed0ed603a45e684c1172d0d2e2138425106903661dc807b010201f4606834b000e47ac06c84270bf62ffc3d68bcc81b3160c2bf85810afa14cc5888e77167900260048bf308461e32005c3b9001619545c784dd1b2203640ec81a7025607ba0d3c03d07721374016801501e208ac01440d98772137407881a701b2062c79341a7877200b400a80f11e9e00f4004807b11f200a4243805909761e342128c1c81b30ee426e80d9036e178a06cc3b909ba19541a58d9080172e3c1e583ef034e20c46218b7101b2002a02ec05d003600f40c0818b113d002e00a803d0b1600242c1857f0b02106412c87d51eca1fec240800b01c20ffc014805518290f2e38a8bac834f12a425d87b1084a3102004c1a70012302a1d6c41907fa3042004c00903430ee42ed91b9084613643d8400980120684211878a834300240d38c028013069c00484a7095a044c1e580e90342108c2128c068013069c605842300121ff43f584271032160c20e83ad0fed0f2e3fe87eb034e160c6058423084e1fdc40c841d075b0f243df4009834e0ee42c1857f0b024b5c24083ad001600242d685ab07961f7c3f58405022646fc474883482272dfc2118112834f0f8462541a1877220543bd881882c715f42c18b0d07721954332872b034e068439381631ece269c3268ad48f5b1e94074422b82a63e320d7c1af0e6a08aa326c3790f5913061dc8747000e160c2bf85810afa13748bd8f7d167a1194588422b8e6608aa259c4b325ad06ae8df83b881d3193407481aa87730ee4211883087fb0ff45fb43b991ca20c463283b91822301c260881b11d310645fb44c1877223946038c65097a300a1dcc8e518ca130401688e510620ee462c88eb171601845d4803311d123ae4728c59106200c4474c1c511d10ee663288eb00620ee462f48eb805a317c63283b900662e3c0308bac91d3106461443b98baa0ee496e45fb810201fc2fd41c5838a0ff2472c4251061121e2c1857d1416121c58645fb977a17ec5fb44c189823012471c9e9056e29d218ac0711855016e02d821b062912e66798eff097112fe25f8cf283f7) (q (ReplayFast.packedGroup 6 0x12bc68c46af8fc2132478643bd802a113c4a98407077a0eec21443bd880e23f441b8f3d077a10a233ac89703f119ae05483fe8c9b00b4623464980c233ca315cdd5163d17261a481d90b91188e061806e871b0e3c03a838c8c3f135467e460985fe0be467945fd86060c0466545fb8db21b3a081cc93020632622f6c45f15f9179e81986af0e81178e5348a63067629e22e1cac1152e0cec58145b7a27635ea2d6d11908a504ce34181328b5700b46f945899a3e3c5c6c983271d7d158e10589fc89f701d4342811e899716c42de86a7011d06ce00a81b308f112fe2ed86570355083676f820d1f2112e601688f489230ffc1278f5f1832114a244c075061d05fe01683ff02fe0d1c47a417f805a4a54244817f061d1226016843300e2247c0e78a3708c60ffc1a08803145105fe01683ff068201c41b18433066e01d4469817f0a3e1664414885b0c0628a2219c0711469106e37f90f0878f1d7c88c83c70db23cb21b1c759146d0c3e0388a3a85bb19bc361429d861e287a0c5c44f1c5502b62118e89031602b432089571161062e21180ad03be0a740c583bb0076107421388071a0a0b742758491091223e468942dd883a34143a284db18623f9c07785e709f5062e14e80ad03be00ec213841d1a0a41fc222907509d6122c0c5429d815a00ec0ef91bf1512176c26f841d1a0a05e405d91d31fce1d140ef92db20ea3cdc3908ca921e237b2114c02d02fd062e05d91d282f3383422386550cae11ca066ce8b0da628aa056c02d031633cc8d791c9015a1c7425f80cd19ea132c6b440cd8e3a2aa47518e9b0df63a82056c03b015a01dc1b18589028604ec2b1818b235e4724210841b019a341428384b902f224cc54e84551d1105e60bc829d08661c8c5b740ad86c616240a18563031600ec7ad85b5235e091c03684270682472425f80ad151e103c6af85ab07f60b74038822914810d8e2c48143031600ec7ad85b50b6246bc8e4836300aa480412383411e56109c25f80ad151e16ae25f871d081e33c438282df14320a1413a802111b1158e2c485630b4f0d1c1b14563884e162401d8f5b068a062c8d791c90b6a168c16f840f0c364a6425f8aa50ac62a9a2d1c3470955132e7518e9b0616132a2c4d1af0da61622265c6fb09962aa22c4d1c9031646bc5c08cc4831700ec8d791c90316050474586d3023e0ba607788fe8317077c0c5818101260b3c45142c999e60b2417f82e91a8d06ce47c81b28b07052c0ef803519c111de23b8a228b03416c8d0814a824323f4090457f89c246c22bec5db0e31010e0788655008515e62ee8e048aef04a490243c5878a15644cf456f8d1e379c697456585fa0bec69745538062339a29ec037023d131e9058952874b0e940ce44c18f7211e20c6c1a71e81060e0c1818d013912ce44290f517c106be2a981ae887700b4054929481ab3e9406a40e9887603a2256c62324e5129e18283071a5d05b6190816c894726e42cc420b8602082a243c66b0cea2912240cef91b0e19ec77d446b8a3a3bea009c01301fa15bc60b839087330e6c1cc8ab688af18ac037442f805a0052209c02d002a16c42dd8a42880b25d403743ff805a0ffa13fc28904fd0ffe1ff819b232a296a1ffc07114721014038891f02a628d40e789c907fe113c0328dd9085e0f045148c611462068490f440580e20ffc52d840508e228d2202c071123e272403283ff089e01c44bf88d3147237641e081a1249a487c34b880c87ff190452d43fd88ba473a1f3c6c901ce19f4341889287af1c2c38781c687a743bc1e7ca5d08210cbe0d6832e8797238c4a343c9a08a3b7c7d243b98772400c64884c3194d0ee66358c6f095231b2021c04324f201d408f4221844211e202ece6d0bd201741a3860880bb430400a8b210eca18fc30f8195084a486422c913b0dea025405380a908e201741dc8f1100de17347c889f51e250ee6860801516421d9431f861f032a109490c8459012a029c05484710846017443283450b4e16dc32b8b9724f2308c2e689cf1ade398417f8d228743015c5b0409b8036162202ec3c9016a0f2c86083a1002a0174212846708e2026c1e583cf257e02d43b283b9074249e4013824f0b9a3c4a1e7c7650772430400a86870b490f2e23392bf08460f2a1d0c055074101760e88a1b0d2a024c0a388b900ba228a04dc467257e11c4211876521820f241dc83cb068e1b247e69219257e1d948608015038e221c3128a0301362d5c28c89e887972a0c5a085848793119c58a40d381a635e21e3c73d0d5207521dcc5790caa188c4cb43ad8bd60f4c2e080288747237c7ca406780ce30821c4c16713550d6e263819c81831c2406089610a82259a1a5c0d708be074a195c2ff1115016e02b805a85c317546ee407f80fe4502135cd5513d904461b6825d03c24954161811084bb296c292822984be0a5a0f5ce6f04be4a520f0c9cf12de0dc44ed4167805a031e0b380c70e220e1c584416780ea031c1c3902f0cae0b7c388870d02ce0cac5dc4167870e0d5465e40c78382195c38987110e1a01d437b874705c2006c817829302ce108c06381e108e211943ff842d05c212ac7c981eb1846214c63f41eb93c6330c2928ddf0f3e0a6443e41e1818e01d432b82e102ce1064211902f0526195c170801b0e221c3425581eb03c2168c8f4845283d7) (ReplayFast.packedGroup 6 0x12942708117042631d41cb827b04fa12b42ff81f503ad09f60dc85bf04f9084e811853880f31bac652404ba37e1b4a015c4871d6236f48df90090056012c3e183fe805746fc80482930055012e3698cf7049a27b2015c27b1b1237948ad84df0282328c025802b042601e420e8eea89bf3c0c72886d319ee29fa25fc7c3049912de178887109c24b1a256c233068a1eaa243ceb10fd248cc11784571d61112e016882e821b043425f8a6486970c848c14333807a2b4a157c49722ce1d3a002c005028905be1498be2812300b494a4047805a177c39c80911cba0ccc36991c9008e07944ab862100de05bc256864112a60abc3a28a6706950abe23b8957005a112c2e2834a82df3bdc048c0910666177c39c80470c8200b431082af02de0a9c43c8a22855f011c2ef87390666190401686d32392255c310806f090e02440f28953055e11dc25b82f1099b1b1c2368807190112de3698273089502467af828f0bbe1ce40488333005a02b432080470c424724917848d8ae61d0c3c34487895a33dc62343338bbe011c7ad8b650bbe13947af8739065e02a41998feb0cfe3fa43d0809f1ebe40241488ccc8667177c83e8f5f0e72139419780a916ca136426f804703ca121c04a90090522167442f90f1191a0ccc03544878bbe26ac3468653013f0c5c04f836688930e442b98318862f0e4418b43fb94d632ec56743d5829600b4030825282df1b4c67b8ffe811b1b4c67b848d153101360a08037027a04dc01684ab249614c40dc807700a6032429e808d07f61b4c1ff8387009a037c08a404d8ad201dc029924b070e05bc02683d487f715a426e868109f6141c6f789d91cba0f560378612811b00b425580c90a7a00dc03b8053249605042b8871d237e13ec8788877011905be25585310c8605ba1dec3bd0d5d0bae6a782eb1b310f26373844884af232412b40a18142109494c43b992de0adc48640a1814211e2093cf8d024d039e0738390868703241ea43178ae602b2163c23720090a0e02a81d4847f1bdc2b7423583b245fa084cf8d0a4e047c07880e8803f121c2c440038f02000c0188317003e130c712401f8506007c1a180310f0204240708003096e130c3cd80ff076e0f241dc85791b1e0b1c11f82351cba2ec46e043c98506007c1a18781000618543cd84c301fe15e41e483fb076e109463943fb858e17cc13d82ab1656009a1e4c3b719563114163823f046a39745958dc28507007c1a180310f0204240708003094a0a0c01a91fd13160fea141c01f0686468401887810212038400184b709861e6c07f8d8f05060edc2bd42838be60a341418e8f09ea37a200fc3430f02000c07f83c9076e007c252849712710f261db84cd120d0d0e314879b045e0b1c01887810212038400184b70986133418b80ff076e0f246ca84a506850f262528e2f003e36641248245079118a63cd822f058e00c43c0810901c2000c25b84c3099a129418b83b7120e0edc06983438bba389478385e70cae47f434892770686239a30ac4c90005024606480910b05179e2ee8fee8b831ce41a285b1138916ce064853c8b5b107421184448ac718a4476862d0329154e85185248a7f1cd47164515807a12860648b96887f22f48a043a3819210fa0aac15504c20e8a07ac09d01ea1282256c44f10ce12b43d944d78da627b225acdf7004a3062188c31109ad12465ec90ee891b27f42b18a24871f17044e643778192284a14ec0c9206909de016813f02721232138c153015210ca107c02d02c703240e8801502c506d61ba8c7518ee19ec73d418f8eca299431e867f0d0e06aa0c0c05d0c81040e25a810282bf14548aa902d0de1054648b820f125501a60348e09061238ba034c2ef00d104662df8524822b276472e40c9815203241ff40dfa26e21da064c02d019202a406f40c982a2119c0648141022a04640e8802d030208cc2df8b61084606d422941518c8202a401680df8546032409c81150232074401680150b7e057c0a880de8237179c19940c98192046c0e8825304a247247d885ac819300b400a80c882a300b400a9052816f02dc1ff819b007e430400a8093031e09c4014837702a109c64af8641084a01741388ec7031e44ec05b809300ea0ffc038803f2182106403086331eb2256c45285b304ee3bbc790829d094a13bc24580fb236636bc66c8a1d092234a491685f70aa62dea1bbc029042e2382138c0b716f2190421284192432423403a8376831f02dc3208425083248648468b7900ea0ddc03880b716f2190402e913b08ce09c40b0921906d2063c01f8f590b621e3c65084251e2509c605b8641084a106490c908d00ea0e3c138437780e20ddc219427196f201d4038843304e20dde367853f147509c603a83771d3502de038864100ba00fc8608615015639e4212847104e2486421989bd0eea0e5c4c08369016e3a52138d2190c821d8487790eb038209c2099c75f026502ce059825282ef082c0bb46ff801e23320a2c5d30e99049e0938144869b003c1a646d58d4e1b522e0c565116907ce03881f2862b00ac18a43b180420ec2012c0250b81010e26e804288270d0420946f983be338a059c6f501651b661058b1280930124765437586ea3c6a367c071146507a661c892c81a7034c6ca408383d2020a35bcf2b0a491abe060846101d512be3578d2719fe))))) (q (q (q (ReplayFast.packedGroup 6 0x91405b803f005a32f41518cd9098e04b447040db852a2072055c295005a00fc03081e501560e5c0499000815700b414a8075007e01ee055807b1f0e02dc258408b8116413a027cbfb02ce1c0a001c34b08320d2c00184231ce5000e027834b084a000c12c8cf280073a6c6e980031c6e3a8401884c9102e1f6441e87d51ec61744740834b00e20b7c5be87d31d460a6c15c8dad033a2eac6b4400381c63b4400180e31ce609043048d6919e60c0c75185af04f62d946d68ea100623a5c26188170faa3d8c1a58419164e3a048188dd28007038c739824119e63a5c26180db00060b446b440db8482038c75181f31da1000e1208cf31d42038c73980311d2e130c40b87dd0f02043c0728e09000605c40708b911d220cdc1a5802d03be177493b8419084a3e1c01f895b1866036c04a820c81c7090405680e284831c54120838f25190ec61db8ed084830d2c12084231ce6013c14b83fe809f013c1a54241871e0cdc120905b066e042a1c7c0ad1ce609641a5c38f050d07ce0f9834b071d07ce67980ad1ce63e143ee879b03e635a21c7c0ad19f23a221b5c0f10b650d2e056836b1ce5042e74584d6809f3a842e884251d3600b41db804f1d4627cc16f8f8f0215013e03884251d3600b412c8cf309920e3c6b48ff9033a1824490822f009e368c71b865707fe0d2c12f885284b300b40308d691d42174421283b706323a6c1d887990fb6096425d8e96876301c418a8023191e08bc24b438f9f0e02a44ad436b805a018467985d51f0a1f6441e82df80e2109420c8e9b1d0247ec750410b84b23e143248d6881bb01b4860801500e602540148641084a1064233913b2432113c06b8163214e447c598863f021607e48128449182e0ec416f80dd05260dac4c88f4b09d21a3c26242df88920c6486c8d7d05f2155a085c0611f0e0a54224832f06d1035e06b8d6b12c5035e32084671f3a035c90085bd0b7626b495f8cbf00e601b40b190c1002a43bc90c824d08620b7c71b8573182e211c3d1836701de042a06bc467240216f42dd89ad02563e7495f84ad197e01cc036807102c6429c860806319b2074c877824d24321ea416f80d7021604f4041810882174afc65f90ef240226b4256810b14463dd2085c8af243217ac095807300da058c7d085091f4a0d9c1c7908881af430406b8015084a2f8c20c85e308fe02bc08542df802a0e441478c1706d6213c16f80fb0e41058e8608162898f3dcc7ac44c589e2044c57344b783a2430400a86950b4112b65a08a8288df005423f908d13690ef6064858b2281049609291f485df176c1c442db8072492a168c07116e9025e36f809685931d8c232859a85672d2c6594125990a328a08cc0150d65030616480518e92339c18282ef1a89012e009813f0095004e0238427002646fc060871d0686050406483471fae4a641db802d1f5a108c168805100f9030602380130192109c8df8fad22b20d0c62b8141068e3f5c94c83b7005a0144211807c80a3219c3578b76802700b40238347084e4a6400984790232412c20a8eb50d6d004e0288047068e3f5c08c904b005a005402085251fba084c6f983ff18760a4c86883e71a063d4400d81250025014602383471fae0464825802d084601447ee852480a300b4109846f1be5011e2118047008a00ec0a5404785b6011c213802d002a1b4c90d84e50292052c028812520ea084c77e40478232412c2139299005a005416d8fe90da6486c7f58d0309ca2c6c0a4832f02961a541de8051024a14d4023907501821c0c1598aaf0c2e2a143928aa285b743443694119896e01140648b97023212dc27286d2823312dc077834505b601141a38fd7005a0464256825c896f109c25b910d098a1b4c1a38fa509d60d7c27e44c5a21a401a25bc4b7068e288a25bc02d0372426401d8530890f341c1798e14890300b4064813f0abd110e7018d1087ab0eec18f4363884a420219ac01b00da17e4221834c82ab07f40ff821502a909f63c181a51775096e3348cf28307060c64c8c6b098a324a11bcfc7046e2da2109c44f098d060e11b8f38813b02740c1877d066907d608984fc83af14848cb87710a8225ea0dac363147105be2298feb0a8905360a68d9480fb00ac758848700fa05040da802d02de018412741b59fae06d40eb81f513f23bda0fac9ed237e1294270871d1d121204064851f17c9075e8df8e891f5a395406483d0836b3a24963856d0cf20f420b7c07d02de05048df84db094a2cfc20e89f7036905be03e8b3f008a3d6c2d8816f03ae46fc12d80c9084e3bf45f585cc83af01f40eb864113d6470c21392c713f1075e0228f5b0b622cfc0b7c02d01923c9c7c680d9205e0d0444a822c80fb46fc36991bf0e2a345a015ceb1090e00ac03e8ef6811b05bc7e2407d8192023435c8045237e33dc09f834300fa3d6c32885b103ae47b45b781e7884e4b1a0ebd2eb13ed01f602284e1258e045c03e91ed1fce3df402f85ef0e8a208c3c8817e80fb045c27092c703ce01143098641096e085c2df802900fa08ca046d1bf03ce00b40eb89ed011a2cfc1a08641153223d47ff821703ea16d48d88095114107d67a58d891fe23c0a046c1d713da0f54029813d237e04dc0238045011a07bc56941d7a37e48f48df86d3241603248df8045167e04e409f8347068a0d0c58c89f51e9a) (ReplayFast.packedGroup 6 0xf360168914872700b47df438f885e3cda1b7c42f1001073601681cc86d700b4461433d885e3382197c02d11950c7e2178a2c862f10bc27f400d885e003217bc42f11b90656217819482d710bc0b542e1805a48d216fc42f11a10b6e21788c885a300b429841a9805a06a215ec42f11890ae601682bc854700b49604285805a360213cc02d1ffd09be217880684d310bc45f4259885e2282120c42f111108c621786e2840b10bc42f41f3805a24c2014c42f00510796016891683bf00b448f41d3805a24f20e4c42f0b9507160168908834300b4495419f805a24fa0c9c02d12c904be0168948825b00b449d411d805a243208cc02d12d1043e016892e81cb00b44a140df805a251a06ec02d12950356016894c819b00b44a240c183ae28143b88a0081031c74878857d0a19019e6908cff07c2341a01cc175050a0fec083886a80631b942014015802a030490d86d30b5e465438a8039006204742ee862114460ab4197802d1cde05d403381d91ef61d9c00986a71682139c18c837107f5019e01680c10c421c54511801524360ab403386d30b5e46549608039023a05d47378d810a2602043428285020e3482040c0150182486c36985af232a1c5401c8031023a1774310802d0102123404fc0ad063102060338715018200e401880150da616bc08e85dd0c42288c90d82ad0f42033401683c101ae0af40ba92c11b02123483285590d46048c28980ad19f2140457d40678182005436980310e2a2ecc4738b1b0102186a00ac0cd01821c54511832f0072188401680d50bba16bc06e80151ffe019c5d98edf1b020e0c28f8e5c80cf188401c871501820cbc51180cd01aa17742d78015013e0374018802d00ce21dc20d8118802b00b400a84990dfa217c764859c813f037438a80c1007200c406a85af023a1774066806d065e188401680150d1e37b44578fd513fe123418f83db0ca6027c18c40dd819a100c06692190e2a030401c80d50b5e047419789ff013e037206ac0cd0062030438a832f0c4200b403880e501be058c85389fb2432190489d80d710ee447c6098e5d19b203748e480d5013d0396066806d0062030438a8a230072188489482a7055a066c89e811d04be0c5c22440df9ffe39bc74585651cba318c28f8bb31b01033601880c10e2a288c310806f007200b432182050b02042c2c183d103c227ec89e85528183188438a8039005a09245b587391db2050c06682db095616d4298834918c20302066c6210e2a00e4016824916d61ce476c81430276168c16d85b50a624324060c3930a5e1972018c031052a48b2033c38318c63972017c497005a066406b802f17021c74737929517c6064c066402f892e093495f85ef01ca125c07180df201a077c017843700ce122c3448e5316da08c2033d2bf092e038c072832f01be13dc2f790f1201a17ec095814903922ecc06b83c100c626bc95280c100ce2a6472e81d31b62170a017c02d092e01cc0cc80e51512240407180df0bde43c480685fb257e2ecc06b822f00aa077c83a80e101f6122c0cf902f018209ec03389371cba3d846c38ef51a1a074c2a5802e81cb125c07180df21e23f9a06fc49701c6037c0ef824d257e039423b84e90bb6108c26640e5892e038c06f8b1b0d1d038e88c824c81bf2ecc040c05501021a3c45780e507b10206544865500aa077c04085af0c02177493c8feb2436388426a848b0b3a038c134846c8103015406f810f0f7a0202087c02d1cba01c40d080b30f7a3e94060929481cb122c02a81df256a039401a8b6d11f2204c14b83811d2d039602a92b501023e2c43989bd006a230414b40e3805a11e420684288103015404092bf049a25f2040cfa501020154071868f091625f41268b6d1b55038e2818fa50102030454480e30d12019c1eb870b0e1e3ef431781bb0091019e3b6806681c7077c32a8fa501020f3402a86910b96122c4be824d166616741378daa8103239c24a8e2124363fac544865500aa00b40ef80e30b5e00e42ee927909aa122c014826908da11e4040842881c7239c7108055005a030494a80df83be00d459282970052122c09740db89ba0daa063d0c10795026e1d7849101c6430406384ab0136039408789830c8600d400a885f01be429c03a8b0b01b627648778dd5104214f46738b57020e198a063d1810e1a4304063809b1616038c3b0812d0b0a0714113800f003244ec75e412da182005402084230c56434204dc12d12be026a096c0db00ea038c86084ab087e260c08784f90b6d043e1c386e91da9026e07180db06921d847bc8b0b021e16c4096900d1daa1ba422983d901360dba096c7611ef24304063834906de114a087c0db0ec23de458580e3218200548c080c70c8211c420885a5069244ec32a836f0a09039686081630c864502071d0ef1662036e02e80b5229e4562055c57107a501ee21e90da80c344243478cc704f100c614a8f5f005a018405b81c100f6339c0388a371e86109420c8e611cd2036c0718e451c9a00c417087d51ec603940558dce81cb0a5401684891f0d038e0388e43067a392a06dc02d052a01ec05b8071146e3d0c2128f5f007e1064730806119ce1bec7228e4d00620b843ea8f630156373c263929505ee37f2055c0710fa60a64151407b852a00b401f80ab00ea01ea055c0ab01b60a540cd80711fa6)) (q (ReplayFast.packedGroup 6 0x3c4a090cb1b22310456458812481f318bc360407d9162084403e83b7183d031e126801504a103065928332815700741ff80c104aa097c14980ab079a0dcc00140ab818209541ff801d04be1904227896b05220a4c21180e7015622bc27c87470036181c3188e7c8157030412a83ff003a097c320844f12d60f441488293084618947c980ab01ce031c1a491450666109412d84ef13c5031e5c08b5f007a1bfc56940c1818e190400e80c720c206c421181b907fe029c212841917c60b4415985cd0182405c09040c7803a417c1b58be3042207746f2801d053201c420e84271dd63bf40eb876e817b223c16a8203031902ae00e83ff017a098482f906106d6007405e83ff04c2418482f8be3042216a4092401d81560074037916700de260c229401d8386026c4f780c707ee00741ff8133015f02a44b740ab92be070a00ec0ab003a0aec15b89eb0c82108c07c80ab003a0adc15d89eb01ce27b40578063214e37841e540f9855e114a00ec0e701ba079422580f90dee00741fb833f1c6e058c18640f983ca112c04d80d4815706840e186410156272c073826b08ce29b405880651bc102ae06383ca803b0fdc1ff80a9038600741b680e707fe045415b80f9070e26141358a6b02ae073481e80ab14dd03e600e8115056e261400e8115056e039c07c8a78817319bc430886f01723fca07cc01d067e045415b81c3095a19bc3a980f90dc20f2c47b815f14da07a4032845507861f940cb40f9803a070c256833f0a2e03e40f4411583420ffc0ae8115070e035208ac01d01ce070c0ae80dd067e0db408a80d50ec2074c0968151059a0c6c3e087c922660b84113806e822b039c0e1801d01ba04541b6839103a6055c0ca873b207a073633c83ca832b074c90b842d065e0f2c87783b5079e1574066415d81ce037408a81950ea619bc00e833f073a070c197869d032e218442b880f0ff2145c37083cb11ee1da40cf861d057e057422786dd0b36155406641978a2e45520cac01d022a070c19f80f981f2057e79a8644822b0ee40e2401d803a19ac4b7401d803a070c06381cd0796039c4f6851f022a057c4f241158d4204520afc0e713da1d6c4e581e30c82119c4f040c7a14e070a00ec1c302e2039c4f683370692031c4f7866f0ea6007439d81070a9e08fc01e813f0a2a104429488f713ca0f2c0e6815e803b031c4f781c3003a04ce07389ed066e03e694383ca818f039c0e1834913da0db41ff838713b6055c84880c7207a1cec90b89e5076a43bc1e7855d13cd039e0c081c30cd604cc0c083ff01ce0db40888579052238147d686371caa0aa43a8823881cf039c109813307fe0654364800307ce0a4c1c880a7032e129445c80f917c6114a07cc4a507fe029c1098133092e0d1488f89c503ba283c21280f9095d065e82f81330d92084c0c084fd0d0e19fc7d48f51031a00940d88e17098e07720cac1810b56039c109813307fe06540cb8c3709fa13b40fa8291007e3d447d4905f09161704826828883eb16ac12e8b1c832f06541ff8293052a029c212823709fa13b40cb89350f3a0fac61d4197965603ec507419589e207d2073c133028200f407380f1068a047c2df821308a60ac461f40e7826605041098453208e06040998141032a416c08886c90426114c01e83ff0dfa0e3c07382b11f1a0f72073c3ff0552097c0738002832b084c229818107fe18dc0ca81970dde1d7c13f82a8832b18dc7d6821308a606041ff8f2b20be3d3412f8abf03290a262128c1e832f1b347d686370d52065a13fc25f0329084e099834504fe04cc0c08013028610742118f5d0426049213fc18100963d347958181092e09fc1088235183109fe0c0806f13d6497400990990b560744156896f0562041c27e4223882a1c7c108419585ae0e4400141339fd60ffc13f905f04c63cac36981330512098c1118194851309fc795862f03023d3427a828912f913d60a5804b08a509fe36983ff24363fac13f876711561b543bf8263026606560ca822484ff0604108921b04fe125c57f92bf055909fe90d818103ba012c13f814a879b0f344b544e981ca0b0c57744e78bda04ba07ec0fd005113960648ad3005203b452644e18d06095c7ab845289a3041c679402d805a1e221c9c39315f910be2688f02807310bc3cb402d805a00e21eac42f07a9084e016821282ab10bc0aa446f805a11ba03cc42f00f10abe01682ae899b10bc2664257885e095a1dcc02d07710fee01683fa891b00b424644df885e158a26bc02d19d91356217859c887f00b421f44c9805a1aba07ac42f01e905460168150841b10bc106418b805a062a0bcc42f02f111de2178476898f00b442141b3805a06ca1e2c02d078908860168220898300b426043ad885e0eb203fc02d00fd0ef601683bc87cf10bc1f34111805a044212ec02d04b907ae01681ea874300b41d044c5885e354a1e5c02d0795130e01688d2853b10bc14e44b1885e1b42256c02d0dd911662178458895710bc390449f885e305a0bac02d02e9126601689dc892300b43dd428b805a0a2a244c02d093d11fe217865e88e710bc2394479805a3492099c42f026511b6217847e83d300b40f44437805a4192218c02d19c9106e2178ab2882300b42af440d885e255216bc02d05ad100e016878687af00b469843d3885e394a186c02d0619) (q (ReplayFast.packedGroup 6 0x2a44095808107462622040c1f3152a16ac0488789004a02d42fa808f07ae11e42cc88250fe22a5c04081eb222e2a341088be107c63ac4020849f22de2a6c2a684271df9020654b81f3152a16ac0488789004a02d40658a910c3604ac2fa808f07ae11e42cc88271f66209440887f1150e056c54d80e1151a08447c18be107f20f8c758804101022a4c0b5864e81032a545e0836d084e0202070c0e11529032e0f98a950b5602443c48025016a023c0658a97162e2a346b391170876452c540839913121304091887b1525009628f89f10a322a643548a8f068e009426f886d0bf102d63c48091152a023c1eb84790b3202d44128a8d1022445c82f825501ee10ec4c440f7950e2a5c1eb8479152a1f3454d808b153236c41e080e1a2961c7c26083f91526150445440d18c4a05da05ac1f307ae2a5404784790b3220ac3bc9228811f1d6c3ab8a991536022e023807980721b4a028c0e7068e11a401cc03900a23154073403980f21a0c01f820900721d7c1a38feb0e3501e6341803f1eb20824028867d0d0a01d43af81670e1a01e47c68347018e412c6a88aff114d01e6341803f0412014455c40138286004a028c04701ce02d401c867d0d061a1404790f103823fac03c83bf253219f43418685011e1aac2658feb0ebe06ec0cb81dc807319f4341803901a2014438587130ebe108404582db038e1aa40c440d18e260144143870b084e0144389831900f31d7c36d9201168206d2028c67d0d0601440d581a704de1d143428079011715ac108407983320d1c04740518d061c2c3af87ef11de1c4c33e807501a201440f480f700fe052a028c56b0e161d7c0e386a900a201d454888ef0a76022c03c40d18e161d7c0e386a900a201d447787ef01c21c4c34280d106ce2a4429d80790ad6022e566850f0ac2102a028c70b0ebe071c35387ef11de1c4c33e868301160b640b78051030b00540a5416f8d0a1c2c3f7807500f21d7c47786830e26022c0f481c70d4e19f416c86a91336109c6c88f8d030a1c2c3af81c70d521a9c3f784e102dd061600a81851cba143c2b58acc830b0be41728d4f1a9212a46a640d1835a06dc0dc8149030a3f62045c6830e161d7c0e382df11de1c4c33e807501a203dc136828a80f31a0c34280750ebe07340f181f100f21c4c045899911f60dec0f48a2e811701e4389800280f311f434181cd0ebe07c40e386850d521a9c3f788ef03c619f403a871b06da059c0fa833900f2052c00a806d03aa0efc33a407981fe36447c6807901160f1429b8ae303ae07ec7d9882708be164a0fdcadf0a262b8a03cc53500f200dc7ec41f580ea1a140fa8f8d039a1d7c0f887ef038e1aa40ea91bf204907d634281cd0ebe07c43f781c70d06052c35486a703ea003c01d8f57204907d60a58f5b155507c6342867d0d06069c0d5848283d323bc0e384d304ce0b7a0f1c685151d075e5718ae1116626620e6c68304621a140739219068e120c10c80c6812f0de404b41c387e232120dac68304ad06a6252823e80d7059c035418f80ba063a04fc1bd013d066e2b582c8833319040e14195819209da0c6c0190dfd061e00d834c82ff039c326417784e600720b0c8c703e503a61dd80be81c303bc35240a5819207ea04fc05901d1024e35a820c80b7085c02d404f8c5e18b41088a26808f0d1c073401fa0ce191c1848abc801b02a4002c047000a003400f804f01263f8c1bb4093833643bc0c6404f800a011c0cd90ef0192063200fc3af008d00360238641084a0ffc006813b028200140c3843e800b00341ff80470c8244ec90c819b21de0d1c0f8822f00e20e5c1c680c902c2119c0028249048e01b403984250126108c20c84b7005224042378fa701c2256400f84a5004a12d494b806703f20f7c8db401f948e1a3c00f4005801a0ffc023864108ce0e340cd90ef072e18cc1a0822f016e024c21180a5049e131495f820107421e7c6b78ddf05320012023c00d02fe054c0238381072e000a023c00d0cf205fa006c3ff02ee003406382190f7a066c04f80750ebe17ec39e804706da03444d4826d09a5011e006819b07fe031c0bb8219013e17ec39e8217078e46540488071146e011c1148195032e3d0c0ee804b1ebe013a0cbc22104221164204871e832b43c41108bdc808f076435f80470631027e006881d013e06361c0800283130c641418ed0813f00341ff881d033646540488071146e032404c81d103320df40c48e6317b900360388a39001a05dc585809f029603240c6400d82ee01c451b800d00ea130c0cb84330972147c0ca4197801a12e4038817707fe10b40d480c70a3a085466c8e5c832b10cc03881b50972065481683fc832b0ffc03880c7042a3364956400d812200340bb819b032a03246338582832b293c001400d82ee0ffc0388b93032a031c94b8217025600341cb419588660c3c0cb8071146e0db411484b90eba1644414885b0cde06543948cd6832f05dc0cd80710a9a25fc0648c67014a0cf20cac43d08a105de0cd817703a220ec1458da721de027c0c6c3ff0296094c1cb90e70ee505de1ff817715fe3f641298251181a475c7af845282ef20ec04fc3ff0336035c0b190ef072e0e0404f4155842a145c3629069066e018c0aa824a82bf1e2421b866f04f10576230845d01bd054672e817705d504ce7308f210d76) (ReplayFast.packedGroup 6 0x42401180fc8213008c2d540fd82fe19bc24c402d8152008c08f85dd052200fc14a8715012a048c028810902661a4432a865701fa2e9c5eb802c81fb008c0168187040a03f2099c579023d048e08f803f233e008c08f85e7052a1c5404a8291007e49e43478a3f0caa00b40c38205068e03f600a901901f9042602885dd0211047e08f80a90e2a008c0bf84fd0b5619cc697810712de008c4d082c30239047e011811f01520a4401f82950e2a07fc0918243024e0aa456e848d0005049e0118175090609e444d87888247008c00a829501520a4438a9019181e049c241802d22de048a093c0a905220a547a0873f15ba0da42b98002823f047c073412380461e2420184d102e9047e38a8015157104267f08690820b0bb471740f7891222da052c32b0bfa368204dc06720de07e202ec1231dc1008e02e8023006a260c30380f680bb02942f483af01360174052895f09e1026e05286410136008c2338423120e114c40480d1a57e01ba02ec0a5020a1c5401e80c9027e04e402e811f094203c432084230212109424985ff151d0176082802300ba0d240ca803d022e355c011801c814b041404d8023014a00f40ca805d06921a3c08b812680bb00f43b2805d031e1bd47bb8480814b06040119099014a034404d88af0136008c320842308a63d5400e8be321460a4c83541279aae0072086cc19003903460c080d0820b190423384230b0a035e95f8452816f025426a40b384e2261203fc41906c500c634d924c804735ac32080310046049c03f8251257e02cc2118ffb013602dc38a8295084a02a4691800305660bec0b940b3884635ba03fc023024e005406b842303f100c601181271b3a00541288cb51e320fa43208c511dc9008e03f80b30136008c01883f903da049c117827b0c820934053847108461094129921900a63b3478f846d033a129413a407f816601fc04d839680ff02cc04d81ed000601fc14b838080ff049c059809b004600c41fc81ed00fe190412680a708ea11c4212921900a63c7c236865a80ff049c05981ed00fe094a059c12702c5008e319822f006217dc01180710751008e319822f024e00c409980030ba602cc0388f9710821e6c011830105ce0bfc04d81051a5e337c67f86570bb6108c086868c820b0b9c0f68105041646fc70741058322026c0938397049a0254199805304a502ce03885f70ba63e5c08280b3108104ce2fb85d3051a3e5c08283a910820be4059c79b004603a2018c31d00e2190401884251ddd00c60f681331a1214ec0938641049a00f4238846704a6486489d8053257e02cc7768163223e00c423687b48267049c72582ff1ff2257c755412792be0014117863304f6190420c81331202049c7668eab1af217dc7cb8105108232543cd8141249233fa093c1330c82109413d822f024e367478f819d09763c62093c1331202190420c842504f618cc09391cd1f2e18447778de30e020a4c0014127826609ec11788410f36008c0938ea5048e35ba093c1330c821094117827b10821e6c011883f0fb6093c0a08d9b024e127440b4133a432190402e84250152026c38a8291052a000c2b9836513fe13c42964127897640da091ccb307d23c4a042c08509ad03de6fb801c81d3390c065cc8b002a322c2118e510196107432081e7084e1ae472e803b1162341405d820f01d202441ed81330246189c1ea80f6824722c47b492db03720c5c299838f2046132207bc73f17b211b413a40e9888a111c3a28477223e2dba03bc0771a0a22c2065cc8b1cce108c065841d1c95032e6ad80cb01c308bc22b40cb80e239740658e690da603842138e610b1e1bec25e8b370cf22cea070c64101d218e45ae845f0231032e2e987930ba621043cd92491c3e339a058c30b19cd024602a803b1c3e2a242ed90d114461ac42668d12811f00f40844081a5321d9c8648311163100960128679011e020454b81f3001a26240e58a9b0eaa0b0c4e7802501221864058842b03b2032c94c87670f5e0d1c2aa8a81024e3fac54987ff0dba056430d8a091521032e54d80e1019602445478a990d1e379c28e84251e2d03860128091151e07cc0408a97011e116c8478a9b24162a643478de708d5032e0128091151e00344c4854f0cf22a6a05ac34709290246048856700490246048802581020092048c091085a2a6a048c1f3001a26240408a970582287405a8547152606bc1618091139d02d60f98081152e0b0450e82c3139e02d4048c09103e6023c0588081152e2a4483187f510b61f8c22d842b0a2e05840aa8788816b023c0408a9703e600344c481af152605648c4905d02560f0439a850917c211ec2f287f281234a6454c408f951a0204012800d010202443c49117033611941c8857306950206853864100e228742278a9503e602a42128423131202d454b809b00ba119c54d8a8d02b6153486e8081150e209403180650fe2273c0478b31056618fc1e090d9216e298a05ac6330049023e006808f0c820092047ca95004a0db44c4809b00ba0e4454c851f174a2a4c20c9080810307cc02e846715322a340588de0804b2a5c54a808f07ae11e40f985ab01221e240128599016a20a4412806310b61fc404083c117c62f8412f8a8d150e359c21d8a811312056c54d808b1532180c19b847481032a542d580910f12009405a80630196)))) (q (q (ReplayFast.packedGroup 6 0x4afc7638fd71e3901660738059009a0374161803080b303440578059018a005433c807100fe21c46ca8d21064e1e9a03fc3b702a6181c33c856712ae22b423289ad00fe1122068c0af006200dc20240af81c202bc0188cad076e15d4229846501a103862e4814a815f02bc02c8cad0a3a145c64a8cb5084232cc33c91bf196e1bec35d8ae915e6322c26d89c2815f0164940804c80d7035406685470239016601880e100620164037814119fe00546bc860700a6009417985d91c1d016600a8d79006208ec074404d809a04442aa9299022a054c08c8bed0246047c01880650cf201640578197035e01ac28b83c3195a26b476e40af8a9e1474789404d815e045433c805902a604642a3804d032e047c01880650ace3c4c659851700d6031624b817a815f01342e38196809b039c33c80590a861294290811f0062019408a87530cda1474026806b0266461c34e81a2809b19e47898cad1e36181c345817b0c3e48047f384650a7d00c60b586b903ca064423080af13de19e44f4851f05762c3c4e58829104a01c442d87c7139201344f2807512de00c437986c30e520cdc4ec8f8b059603140018351070e276a018c19103ca02bc4f780750576272c03889c9006203161b681b303c100c605789ef0cf227a40f2816b018a4b24394819108c2147c587872f004a01d44b780310cce19c403889c9104a1f1c44c889d00060e1c4ed81570e620d4a062c02502d619cc4f1819103ca1ae405789ef0cf227a403a896f009a2794230851f161e209c7d989d905fa0c0c88d88b313cd01360c8816b015e27bc33c89e90a3e079403889c908c22c3c414885b039e487c7c483370cca013414e896f004a06440b580af13de19e44f4851f03ca0aec4e58b1713c218bc0628461161e20a442d8f89039e487c27988271f660bf418188b3055a279c88c81812295013600a804d021e0092057c0af02d607940c881490a3a145c4f189e502a605ec16281af12ae25bc1e0873513ce11947f389e108f612ca0a4c0af029207940c884611dee11947b6810d821a3b720a4c191015e052430581e508c205ac77b846513c205ec1e08be10fea1f8c42d83f507e6018c1db917d046a0cdc38a86d705ba38720bdc1d90256142c8c491ed0d5a15542b3849a829307940c8846102d61d64780846513c2186431d88451096202c3fc82bf17c2279478c83c102d614741f089e306523b32057c071139202bc4f4819102d61ae428f81e50576272c03889c9039e1bdc2308187104e3ecc0a489db04be417c05e91c2829315340bd410f86560522058c9d30db2275a047c0bd03b9008e011808f08be043a052c0a51aba02c47354085888202120dcc463222906d65c080248367097c03441b19cba018c07483b700aa39220d5c39b0d462e620c9d03310ee059c811417f82d604e410a832c829333241818d9e81870e1c0af40a7837e33fa040c02d049901de020849103a20c7a024c465033d00ce09580810469003e007801900da0af2013c1d101920522000c56b0001008e230845d032500062138023000236241f58d788003008c213841f0dee01c40008eb11dd63c0401980488003240421583eb1d563b347b7883910823d943cd800103ee08bc3114023884e107c38986f700ee3654776834b1e320a3401180a702fd008e2fb842b0ba63dbc41c88411eca1e6c00081f7045e030c011802680ef3ac47748e851b0e3be4019828d009317dc46b822f0091009e01388d71b29008e0118076809f008c02741a7804613a203ec02300f9004e011801282bf008c0af419b8046088a025c0230095066601183fa8143008c050419780462b920c8c02313d5063e01184e68313008c0d941878046128a0c0c023098105fe011822882eb008c0ba40eb804603aa0bbc023072505ce011843082df008c27e416b804605fa0b1c0230571058601182a282b3008c1424155804645ca09cc02304f104ce0119028825f008c53b412380462b6a08fc023025d046601189a0822b008c581411180462bda087c02302310426011810e81b3008c4c3408f80462d72035c02315dd01660118b04805b1c54035803d019204e409f8141022e07bc014808f056a0164127801d054e167c016406ba37e032406c81bd03620504035408fa37e114a035c453011e3b2a034c01f052d00fe03a801f005b008c0888002803f008c14a801f00a200b4148803f012a48bc2b885dd0d024034878806b02120aa408a83b300d219e426c80bb11620e3c1788ef6822b01ac20e80151d95042601f919f0d0217741228109083a07742f781c908124afa084c0230d0201a433c80bb0bde0452035c023003e0a540168571201a00fc917919f0d02177404a805100ea0a4420c80690212087c10e82430432173c03583fb0f1205d41c182b906e2240a084d22f0bba1a042b8900d00d243c48cf80510552008c13c844f0cca01d42f883ad054604242328285078a031c19b87b6821310b405ec023042101a611886050391007e148803f052a007c04a80a9017a042401181ff030e12342b98029043201a2084c0bd015203f60118402817b0a540014069893e429487181c8803f3f5c00e8579005a0a4401f82950e2a01a470281090b6202f42778715002a109400f40bd81f63e4c7d28a0f10d22f3c05e4069804603f42bc82950e2a16ac0348d2e81fb) (ReplayFast.packedGroup 6 0xec2d389f70b2e1ac42398f688027004c1774065804a07b46178017002200940078423084e009c0c883411f4a011e275835f032d009e217830b24b9005e00b8011004a018c1db80e906560bfc0b38d0305de3fac32b8b73014614d490d8a230aee14ac107841d08463da40c5925d01d6343a008c071004a003c0f68027028200440238c2f00ca06742528bcb1b7e12ec7144065804e00140088141004a07b404d8497048e333c1498be300120a6c66982f31b990046013814300e2003c0f68005008e01940b386570d1e2dcc25282cf052625f41a0824712da10942b3801102b20674758860f0a3e008a032c027028201c40078059046e067202cc0a70049009e1b68071004a003c0138059019200142c5806b00ca167c039819d094a1a3c33c8387002205640cc813924c605d2039c02500c603a41738e0e80cb009410581b105ee0192035c1ed00b204f4002858b019200dc01380e7209601b412082f71fd6019401c83911172139412f8b3280cb01c4012800f03da082c1d280b080b3009c00bc0170049009e013813700a3162c0778037094204f412c888d00a60162013c071001e009c0b380650d1e12940ce805080cb009c0b380050526014407380c700e2003c0f6819d012a02a425284d5072222e41698b331b56417c05081dc80a3009403180e905fe33fa013c071004a003c03181ed029e0cac0528ce701d200141ad830b249239943ca883d052610946e88f710c720512003c7471182001a00cc02500c603a417c82e71c01005e0f688971bf5004682f8be3011d003e117898300dd0026004800f14de159c00b867914f606842c69299016629e40e5802500221ddc539400f894a005c004867914f604bc2c6802700a229e46c5800f14e23e2443088590fce201442880b30a9e309c04b84cf14e6066423d8c00801f00242c6800f02e202ca007c12f00a229e40048679094a362c01380190342118400b8a7b003a26142a7812b001e0cdc0b484351df608ac23d8465074d003e095800903b204bc0d08461094a005c33c8a7b0eaa0074007917d00c601cc03288610d7a1a5c34f911f1fce29a44b18659062e03d2032c7d1100a0fd426783c108f6141a028c02700121d9c09781a1003a07643d783470bae003c53486d514da0f64936861b14e1009e004801d0a3a144453c80b514e1006600b80090cf229ec00e81a900321444538834717650066004867914f6009433b8017035204bc3aa81a10b7226140e5854f06fe10e468f855514e5005e00b8a6f0012163405981070049005e07f8009002e171c53c401780121634059867914f600445398547003a0b142b387351e26145c5388bb3046a3f9c1a080151f4a38a40124011825e00240d0801d082e06bc3998a710a2e2fb42ad8a6d096249b41a08a68801329d40088a7900120db4013806b0716261401283870332498c53781a1025e1d740ab857108c6073c038801d0a3e0ff40808829104a29a442d87c70682064c10d887314e23dac00b83b5069e29cc1e48259003202f46884019885610042038d08802f04bc53a81a1039e004453c851f07fa20a442d802508c61d745388f6b0606461a008c011011629ea008c01d14ea068409784630eba009c004836d0dee00641c289850a9a43744138fb3002203fc55c806304f9004637b8027001229d400c8385004a06840978463054a2612004ca75002206840978463039e1bdc00c8009003a009404c89850a9a0dfc86e82a520f220ac07f81a50ef2033c0318ab880230044013801f14ea29ec012805114f204bc0d08199003a01a403a8b2504aa02244c2837102ae498c3e5907914de29cc29d864f0f9e48bc47e81ad036e137426a8146802329d40d0812f004e29ec0288a79004a0044537851b0ce6448c4138fb300f6007c03a89850a96041c0be82f91b290046013801d002e0044534401794ea00940288a7903421a7c19d92c8802301a413386e900220d04209812907a6005c38b833102621be419981fd0369006653d81990032019408480d908be056a032c19900fe01944c2407f8332071422e815a803302a4145806a8023004400c82650b9d01ee7dc912280d729ec004c1a1001229e2013c071142d002609780271052216c00440278a3e448a004c51f00121d5c37b815f0d7a1b0c34f869d066e058c0b08135004d002600492cf01b10026012837f0a9a073c37b858d0272057c097806b08c63f248ae807b1052209441686350e521cb442d80090172304c0b9911b0bc501ae09781b914e50196231815a80bb045c0c4841a809301244ef405986ae046c898404d894e382a024c02b1ee100c60738030806705740c74031806600c40bb804900660134231818e809b01240e78025006205ac19f921f034e4b2433086970755012606e803301be147c03881df0062009419f8049019a003408e86e1136e2f4400e80d502de074c42a838704d244f2024c07103be02a4018833f023e00cc06f845d078a047490f8d71136e039434b90c502dd00ce018867900b2012403280d50a6e00cc06e851d138d00ce026867900b200c403280d50eaa054c08e80490a6e018c94c87af025a175c2aa819f019a18640d5803301c9012602e853b25324b1c0a980590cf200c4032806b01ba06bc07280490a2e0f0c086405d80b200c4031856712ae3c4c02e846507de)) (q (ReplayFast.packedGroup 6 0x5c0068003007a000401f8141026e014c0138025027a0d0c028858b08fe141c8df801100c205440bf8594802f006400b8003007a07fc147804d002a0034008806b06e9005e001802d018d00360018017003600a40ff91df051e003402b8343062500a600d800b8006002c02383430119002e02f803d028204f42c58ad305ee0dbc00583130041006e00f8019897e000a00bc003007a0044016868f018e13741898057022e013a001c01f0005004e1899119003612aa006c28f002a00441288453120e44646d5805700e221ca001c025005e00d401b800d049e01640018017083a27da001c059185e05b4001400d806e00bc0338013001a176c05f80328027004c1f28018801b00bc0338035048e00dc020801100aa04ec0a1800d03de10740148427258e062c05d803923a601bc24584ea806b00bc012825300c600d401b80cb021e176c05f8072806f010c017c423008e00bc22780250022018c123803f078204ec0a1800d03de13542128045185e012c05e8039006e00aa025c67908ca3e744e84037878a00dc0aa8fc2808b03ec04f835c805f108c12980c7006a00fc0718095084a024c0b2802e8087019c02280128023039c1a38010807f00fc00a84528077397471f8015004d00460088075002a031c46d8ab908a6010c090401180b621b412980650022012c2c588db00f200fc12c822500ad004602d88db00f2486c511803b044a004202dc05b00ea005406388db08a62ae4021831280b7094c063806d00b6094c436807700f6012c03986d280f7031c40f803e80ef094c4368077009601cc46d4077a096094c063803f062603ec05b407580960612039c5db08461074033809102f2062a022c3eb008901c614c80c2800300040a6406f8532049a035c29902bd00260cd800880cf00046c44065866a0022030c001073d016e14c828080b3000463a405797c60022027c2a10011013643c8008808f00040694045800235e201fc00103f100ee242800880733cac004403785320562015c2990271009e0008d5a80430a7c004401d84c6002200dc261001100660008d82802700046ca40119e820022001c04d000500060008030801f47d40e1812523ea0f9464d4001800207b412980250026003c0f68921000600b4008401380e208bc00c8013005a006c012800f0002321c0ce84a50b0e040a00dc01903da004c0168071004a08bc007801b07de06741f68b95094a109443180f10925006e009802d003200940078e0f05ea3b3a009c019004a003c0f6801320e20fbc5e54019804a003c00081ed076e0064016884d0036108c1f8802a8037003c325401980e2009400781ed002600642e983150f2a108c20e883d08861e4c6344019801e1f12009c00f00020e52008c00f060e0412007c0310022003c0f6800104a6093c012801900262ec401080771762006c0078321238a000403481b306c234cc360822d0fde22bc33c84230b5a062c0924019832a01a4060813f00b5004600781ed0002094c1278b2b004a004400c8423084e009c023401986b20c8432b85db02ce0bbc5d886930d961fbc00d82b11aa1004600781ed0002094c12783210f56011407780110071003e018800f003200740f68001208247140d98004803b0094007800103da00740018307176d007600e83ff001e009400e801301920064000806904be00fc1b98ed0803b0064007800103da41041278217003a44c45e78332803b00dc0124019803a006400081ed049e34cc2294037800207b425383b1040d00462df8232801f003c008913106aa00dc82f80ef000200f406b8a0e806f003c0088019007200dc00e40399e9616f43d5822d00ae08ca01bc00103da093a00cc00103da094c00e4011801e032400c80110642003c01681ed006e0e3430682d50bc221d201bc321064603bc192802d007a3e8c2508a0f0b7e04fc39b80870f0a0272008c011001e00041558019031a02541994019803a00461a081ed0002094a007c0010022059c32b800f003200dc1c4875100de15dc0a383a303b202aa01bc0e7003300440f6800f0cae059c000824f17620c844298021003603cc1aa801907121a3c0ed9099081a013c7a0401980022ae2008c02500b201c400081ed0022067411e848e8023060c08983ed084a0b1a007c14b0003018c0128011000200ec01b802d001e006407482f90159003e01d8037005a00d4000801100e2003c0f683bd0b1601a4054819d094a04f42d982250a4e181c076803900c20a7c040403b802200940008d84806f0004008802503da103c0a08f328003019400080db006e1284271874722f600b40778011077a162c064813d00d242744464001804a004400080ad060a019400b803b00e2434444884a50846107492e8d191a4234b46938d111a121c0461e858f0a461542000c065002200940f6806b00020c14001400199e6019c24b8143027600141a081ef00d200342a491c51f4a401c12f809f010a03dc07e8001085101ae01280110c12339c1828e3680cb0194008802500c601ac05682f90282032a035c065006e1284252801100e20094007858b066605040ce806d193a042a032c011004a004e2538002802300440098051076e009403191bf0282082c0744051826e050402840178afa00e468140138022005c20e842303da0194009802515122f2c22183e5090e) (q (ReplayFast.packedGroup 3 0xc000802d237e002c01f40018002000c0a0801f0031000600680010e3a00940018009002a07fc2bf801a8013005c1294001801a19e4001803d003a00fc00481410002003c03e91c908422f6402e40098006003433c801d007e002400a81ff001e01f42bf841517b22bfc2264009803a00fc1db800d004a19e40088061004600ac0048048803b007c014400b801a0e1c0639119001621cc1478daa801b007c0064013807a0c4c00e801280373b4448382fd007500360068003002201a400c8017237e0204347803f00be020a00cc003049e00040238343083a108c4fb4017964a000c008814100c20ba426a400d803e) (ReplayFast.packedGroup 1 0xa00c40018001237e00fc00480690006000401680c7007a446495f805f0bde001c7c580f90f22207c07680f10042004c17186988013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33845 : (runProg 6 (evenMask 217) (s33845,get4 s33845 0) p33845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h52 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z906,Z5303,Z906,Z906⟩,⟨(R Z1894 u38 38),(R Z6550 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z7578,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z3931 u32 32) u96 96),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1080 24),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2105,(R Z6777 u118 118),Z2105,Z2105⟩,⟨Z2997,(R (R Z7709 u52 52) u116 116),Z2997,Z2997⟩⟩,⟨⟨Z465,Z4688,Z465,Z465⟩,⟨Z1303,(R (R Z5749 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2214,(R Z7135 u118 118),Z2214,Z2214⟩,⟨Z3197,(R (R (R Z7830 u52 52) u116 116) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u70 Z702 70),Z5083,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1520,Z6143,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7260 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3747,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R Z5334 u90 90),Z960,Z960⟩,⟨(R u102 Z1961 102),(R (R Z6591 u52 52) u116 116),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2837 127),(R Z7618 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),(R Z4260 u90 90),(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1168,(R Z5563 u90 90),Z1168,Z1168⟩,⟨Z2134,Z6863,Z2134,Z2134⟩,⟨(R u63 Z3036 63),(R (R (R Z7730 u52 52) u116 116) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4791,Z512,Z512⟩,⟨Z1369,Z5832,Z1369,Z1369⟩,⟨Z2295,(R (R (R Z7164 u52 52) u108 108) u116 116),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R (R Z7850 u52 52) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5145 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6195,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2504,(R Z7292 u118 118),Z2504,Z2504⟩,Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z987 24),Z5397,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2016,Z6659,Z2016,Z2016⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7648,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4406 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),(R (R Z5605 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2150,Z7046,Z2150,Z2150⟩,⟨Z3094,(R (R (R Z7760 u52 52) u108 108) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4852 u32 32) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1428 76),Z5855,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2352,(R (R Z7199 u52 52) u116 116),Z2352,Z2352⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z753 79),Z5188,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z6330 u108 108),Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R Z7383 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3574⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1052,(R Z5419 u90 90),Z1052,Z1052⟩,⟨(R u36 Z2049 36),(R (R (R Z6704 u52 52) u116 116) u118 118),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2958 113),(R (R Z7682 u52 52) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R (R Z4544 u32 32) u96 96),Z406,Z406⟩,⟨(R Z1286 u90 90),(R (R Z5733 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2180,Z7106,Z2180,Z2180⟩,⟨(R u63 Z3140 63),(R (R Z7791 u52 52) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4897,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z5871,Z1491,Z1491⟩,⟨(R u102 Z2382 102),Z7238,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5260 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1820 36),Z6494,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z7459 u118 118),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z914 u90 90),Z5308,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1900 102),(R (R Z6558 u52 52) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,(R (R Z7585 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),Z4018,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1089 24),(R Z5525 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2112,(R (R Z6815 u52 52) u116 116),Z2112,Z2112⟩,⟨Z3008,(R (R Z7715 u52 52) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R Z480 u12 12),Z4753,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1307,Z5817,Z1307,Z1307⟩,⟨(R Z2238 u108 108),(R (R Z7149 u52 52) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3203,(R (R Z7835 u108 108) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u70 Z706 70),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1536,Z6154,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7275 u52 52) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R (R Z5341 u32 32) u96 96),Z966,Z966⟩,⟨(R (R u102 Z1971 102) u118 118),Z6615,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z2847 127),(R (R Z7627 u52 52) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4292,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1177 u88 88),(R Z5571 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2138,Z6873,Z2138,Z2138⟩,⟨(R u127 Z3050 127),(R Z7739 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4797,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1376,Z5840,Z1376,Z1376⟩,⟨Z2319,(R Z7168 u118 118),Z2319,Z2319⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z735 15),Z5173,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6219,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),(R (R Z7340 u52 52) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z1010,Z5402,Z1010,Z1010⟩,⟨Z2027,(R (R (R Z6678 u52 52) u108 108) u116 116),Z2027,Z2027⟩,⟨(R u49 Z2920 49),(R (R Z7657 u52 52) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,(R (R Z4472 u32 32) u96 96),Z353,Z353⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R Z5657 u32 32) u96 96),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2154,(R (R Z7050 u52 52) u116 116),Z2154,Z2154⟩,⟨Z3101,(R Z7764 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4856 u32 32) u96 96),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5859,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2360,Z7217,Z2360,Z2360⟩,(R u127 Z3259 127)⟩,⟨⟨Z758,(R (R Z5197 u32 32) u96 96),Z758,Z758⟩,⟨Z1782,Z6406,Z1782,Z1782⟩,⟨(R u113 Z2538 113),(R (R (R Z7395 u52 52) u116 116) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3874,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1059,(R (R Z5432 u32 32) u96 96),Z1059,Z1059⟩,⟨(R u102 Z2060 102),(R Z6710 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2971,(R (R Z7686 u52 52) u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4548 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1291,(R (R Z5737 u32 32) u96 96),Z1291,Z1291⟩,⟨(R Z2184 u108 108),Z7117,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7798 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4901,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1497,Z5991,Z1497,Z1497⟩,⟨Z2386,(R (R Z7245 u52 52) u116 116),Z2386,Z2386⟩,(R u127 Z3298 127)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5264 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1827 36),(R (R Z6522 u52 52) u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2633 113),(R Z7474 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5313 u90 90),Z935,Z935⟩,⟨Z1912,(R Z6563 u118 118),Z1912,Z1912⟩,⟨(R Z2777 u38 38),Z7596,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u70 Z281 70),(R (R Z4146 u32 32) u96 96),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u70 Z1108 70),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2119,Z6842,Z2119,Z2119⟩,⟨(R Z3015 u90 90),(R (R Z7720 u52 52) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z484,Z4764,Z484,Z484⟩,⟨Z1313,Z5823,Z1313,Z1313⟩,⟨(R u36 Z2244 36),(R (R Z7155 u52 52) u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3216,(R Z7842 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u70 Z714 70),(R Z5114 u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6160 u52 52) u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2475,Z7279,Z2475,Z2475⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z971 24),(R (R Z5367 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1990,Z6631,Z1990,Z1990⟩,⟨Z2855,Z7633,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z4306,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1183 24),(R Z5577 u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2142,(R Z6877 u108 108),Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R (R Z7751 u52 52) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,Z5844,Z1390,Z1390⟩,⟨Z2342,Z7175,Z2342,Z2342⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z744 79),Z5179,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6226 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),Z7352,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5408,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u36 Z2035 36),(R Z6686 u108 108),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2940 113),(R (R Z7670 u52 52) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4528 u32 32) u96 96),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1259,(R (R Z5661 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2162,(R (R Z7065 u52 52) u116 116),Z2162,Z2162⟩,⟨(R Z3120 u108 108),(R Z7768 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z618,Z4877,Z618,Z618⟩,⟨Z1470,Z5863,Z1470,Z1470⟩,⟨(R Z2369 u38 38),(R (R Z7224 u52 52) u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3264⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5228 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1810,(R Z6430 u108 108),Z1810,Z1810⟩,⟨(R u49 Z2547 49),Z7433,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3613⟩⟩,⟨⟨⟨Z179,Z3879,Z179,Z179⟩,⟨Z1070,(R (R Z5458 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u102 Z2070 102),(R (R Z6745 u52 52) u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2980,Z7693,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z441 65),Z4636,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1295,(R (R Z5741 u32 32) u96 96),Z1295,Z1295⟩,⟨(R Z2188 u108 108),Z7124,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3165 127),Z7819,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,⟨Z1506,(R (R Z6019 u52 52) u116 116),Z1506,Z1506⟩,⟨(R u102 Z2391 102),Z7250,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3327⟩,⟨⟨Z881,Z5288,Z881,Z881⟩,⟨(R u36 Z1836 36),Z6530,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2645 u116 116),(R Z7488 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,Z5323,Z950,Z950⟩,⟨(R u102 (R u70 Z1954 70) 102),(R Z6581 u108 108),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u63 Z2814 63),Z7612,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4209 u32 32) u96 96),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1129,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1129,Z1129⟩,⟨Z2128,Z6847,Z2128,Z2128⟩,⟨(R u63 Z3019 63),(R Z7726 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4776,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1362,Z5827,Z1362,Z1362⟩,⟨(R u36 Z2253 36),(R (R Z7160 u52 52) u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3226,(R (R (R (R Z7846 u52 52) u108 108) u116 116) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z720,(R (R Z5141 u32 32) u96 96),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6182,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2479,(R Z7286 u108 108),Z2479,Z2479⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z976 24),(R (R Z5371 u32 32) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2009,(R (R Z6643 u52 52) u116 116),Z2009,Z2009⟩,⟨(R u24 Z2875 24),(R Z7641 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z334 79),Z4354,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1189 24),(R (R Z5600 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2146,Z7040,Z2146,Z2146⟩,⟨Z3071,(R (R Z7756 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z594 76),(R Z4823 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1396,Z5849,Z1396,Z1396⟩,⟨Z2347,Z7191,Z2347,Z2347⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z748 79),Z5184,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),Z6306,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2529 113),(R (R Z7367 u52 52) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,Z5414,Z1038,Z1038⟩,⟨Z2039,(R Z6695 u118 118),Z2039,Z2039⟩,⟨(R u113 Z2952 113),Z7677,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4536 u32 32) u96 96),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1280,(R (R Z5728 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2170,Z7097,Z2170,Z2170⟩,⟨Z3124,Z7781,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4889,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,Z5867,Z1480,Z1480⟩,⟨Z2378,Z7231,Z2378,Z2378⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5236 u32 32) u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1814 u100 100),(R Z6442 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2551 49),(R Z7448 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z5462 u32 32) u96 96),Z1075,Z1075⟩,⟨(R Z2081 u100 100),(R Z6759 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2989,Z7701,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z450 65),Z4658,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1299,(R (R Z5745 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2203,Z7131,Z2203,Z2203⟩,⟨Z3182,(R (R Z7825 u108 108) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z694,Z5071,Z694,Z694⟩,⟨Z1510,Z6118,Z1510,Z1510⟩,⟨Z2397,(R (R Z7254 u52 52) u116 116),Z2397,Z2397⟩,Z3395⟩,⟨⟨Z888,Z5296,Z888,Z888⟩,⟨Z1871,Z6542,Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R Z7573 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z5304,Z909,Z909⟩,⟨(R Z1896 u38 38),(R Z6551 u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z7581,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4006 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1083,(R Z5514 u90 90),Z1083,Z1083⟩,⟨Z2108,(R (R Z6790 u52 52) u116 116),Z2108,Z2108⟩,⟨Z3002,(R Z7710 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z476,Z4694,Z476,Z476⟩,⟨Z1304,(R (R Z5750 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2229,Z7136,Z2229,Z2229⟩,⟨Z3198,(R (R Z7831 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨Z703,Z5087,Z703,Z703⟩,⟨(R Z1522 u32 32),Z6146,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7262 u52 52) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R Z5336 u90 90),Z961,Z961⟩,⟨(R u102 (R u70 Z1963 70) 102),(R (R Z6592 u52 52) u116 116),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u127 Z2840 127),(R Z7623 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z290 70),(R (R Z4269 u32 32) u96 96),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1171,(R Z5565 u90 90),Z1171,Z1171⟩,⟨Z2135,(R (R Z6866 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R (R Z7731 u52 52) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4793,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,Z5833,Z1370,Z1370⟩,⟨Z2300,(R (R Z7165 u108 108) u118 118),Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z7851 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5146 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6210,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2505 u108 108),Z7296,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,Z5398,Z998,Z998⟩,⟨Z2022,(R (R Z6663 u52 52) u116 116),Z2022,Z2022⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7649 u52 52) u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4426 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1201 24),(R (R Z5606 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2151,Z7047,Z2151,Z2151⟩,⟨(R Z3095 u52 52),(R (R Z7761 u108 108) u118 118),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4853 u32 32) u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1429,Z5856,Z1429,Z1429⟩,⟨Z2354,Z7201,Z2354,Z2354⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z754 79),Z5189,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),Z6334,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2534 113),(R Z7388 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1053,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1053,Z1053⟩,⟨Z2050,(R (R Z6706 u52 52) u116 116),Z2050,Z2050⟩,⟨Z2961,(R Z7683 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4545 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,(R (R Z5734 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2181,Z7107,Z2181,Z2181⟩,⟨(R u127 Z3151 127),(R Z7792 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4898,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1494,Z5872,Z1494,Z1494⟩,⟨(R u102 Z2383 102),Z7241,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5261 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1822 36),Z6502,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2594,(R (R Z7465 u52 52) u116 116),Z2594,Z2594⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),Z5309,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1905 102),(R (R Z6559 u52 52) u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2768,Z7587,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z275 70),Z4034,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u24 Z1091 24),(R Z5528 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2113,(R (R Z6826 u52 52) u116 116),Z2113,Z2113⟩,⟨Z3012,(R Z7716 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R Z481 u12 12),Z4756,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1308,Z5818,Z1308,Z1308⟩,⟨(R Z2240 u108 108),Z7152,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3209,(R Z7836 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u70 Z708 70),(R Z5109 u90 90),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1546,Z6155,Z1546,Z1546⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7276 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,(R (R Z5352 u32 32) u96 96),Z967,Z967⟩,⟨Z1977,(R (R Z6618 u52 52) u116 116),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z7628 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z294 70),Z4298,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R Z1179 u88 88),(R Z5572 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2139,(R Z6874 u108 108),Z2139,Z2139⟩,⟨(R u127 Z3051 127),(R (R Z7745 u52 52) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4802 u32 32) u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1382,Z5841,Z1382,Z1382⟩,⟨Z2326,Z7169,Z2326,Z2326⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z741 15),Z5174,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6222 u52 52) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),Z7346,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1017 u88 88),Z5404,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2028,(R (R (R Z6679 u52 52) u108 108) u116 116),Z2028,Z2028⟩,⟨(R u49 Z2921 49),(R (R Z7664 u52 52) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4522 u32 32) u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1235,(R (R Z5658 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2155,(R Z7051 u118 118),Z2155,Z2155⟩,⟨Z3110,Z7765,Z3110,Z3110⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4857 u32 32) u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1447,Z5860,Z1447,Z1447⟩,⟨Z2361,Z7220,Z2361,Z2361⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z760 15),(R (R Z5211 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z6410,Z1791,Z1791⟩,⟨(R u113 Z2540 113),(R (R Z7396 u52 52) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3595⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,⟨Z1063,(R (R Z5443 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2064,Z6738,Z2064,Z2064⟩,⟨Z2972,(R Z7687 u118 118),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4550 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1292,(R (R Z5738 u32 32) u96 96),Z1292,Z1292⟩,⟨(R Z2185 u108 108),Z7118,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7800 u52 52) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5059 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,Z5995,Z1499,Z1499⟩,⟨(R u102 Z2388 102),(R Z7246 u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5265 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1829 36),(R (R Z6523 u52 52) u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2634 113),(R (R (R Z7480 u52 52) u108 108) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z5314,Z940,Z940⟩,⟨Z1923,Z6566,Z1923,Z1923⟩,⟨(R Z2778 u38 38),(R Z7600 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z4148 u32 32) u96 96),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u70 Z1110 70),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2121,(R Z6843 u108 108),Z2121,Z2121⟩,⟨(R Z3016 u90 90),Z7722,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z485 u12 12),Z4767,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1314,Z5824,Z1314,Z1314⟩,⟨(R u36 Z2247 36),Z7157,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3222,(R (R (R Z7843 u52 52) u108 108) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z5116 u32 32) u96 96),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1550 u96 96),(R Z6162 u118 118),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2476,(R Z7283 u108 108),Z2476,Z2476⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,(R (R Z5368 u32 32) u96 96),Z972,Z972⟩,⟨Z2001,(R Z6635 u108 108),Z2001,Z2001⟩,⟨Z2859,Z7636,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z4308,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1185 24),(R Z5581 u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2143,(R (R Z6878 u52 52) u116 116),Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R Z7752 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4819 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,Z5845,Z1392,Z1392⟩,⟨Z2343,Z7177,Z2343,Z2343⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z745 79),Z5181,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6230,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),(R Z7357 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5411,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u36 Z2036 36),(R (R Z6690 u52 52) u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2943 113),Z7672,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4530 u32 32) u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1273,(R (R Z5662 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2167,Z7072,Z2167,Z2167⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7773 u52 52) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z619 15),Z4879,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,Z5864,Z1471,Z1471⟩,⟨Z2375,Z7226,Z2375,Z2375⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z786 79),(R Z5231 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1811,Z6434,Z1811,Z1811⟩,⟨(R u49 Z2548 49),(R (R Z7441 u52 52) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3880,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1071,(R (R Z5459 u32 32) u96 96),Z1071,Z1071⟩,⟨(R u102 Z2071 102),Z6754,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2981,(R (R Z7694 u52 52) u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z446 65),Z4638,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1296,(R (R Z5742 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2189,(R (R Z7125 u52 52) u116 116),Z2189,Z2189⟩,⟨(R u127 Z3166 127),Z7822,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z5068,Z690,Z690⟩,⟨Z1507,(R (R Z6020 u52 52) u116 116),Z1507,Z1507⟩,⟨(R u102 Z2392 102),Z7251,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3352⟩,⟨⟨Z885,Z5289,Z885,Z885⟩,⟨(R (R u36 Z1839 36) u52 52),Z6535,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2700,Z7567,Z2700,Z2700⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,(R Z5327 u90 90),Z951,Z951⟩,⟨(R u102 Z1955 102),(R Z6583 u108 108),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2815 63),(R Z7613 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z4210 u32 32) u96 96),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1130 24),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2130,(R (R Z6853 u52 52) u116 116),Z2130,Z2130⟩,⟨(R u63 Z3023 63),(R (R Z7727 u52 52) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z498 76),Z4780,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1363,Z5828,Z1363,Z1363⟩,⟨Z2254,(R Z7161 u118 118),Z2254,Z2254⟩,⟨(R Z3227 u118 118),(R (R (R Z7847 u52 52) u108 108) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5142 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6186,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2501 u108 108),(R (R Z7287 u52 52) u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z981 24),(R (R Z5372 u32 32) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2010,(R (R Z6644 u52 52) u116 116),Z2010,Z2010⟩,⟨(R Z2880 u52 52),Z7642,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1192 24),(R (R Z5601 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2147,Z7041,Z2147,Z2147⟩,⟨Z3087,(R Z7757 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4827 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1398,Z5852,Z1398,Z1398⟩,⟨Z2348,Z7193,Z2348,Z2348⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z749 79),Z5185,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1755 102),Z6310,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2530 113),(R Z7368 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1046,Z5415,Z1046,Z1046⟩,⟨Z2040,Z6698,Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R Z7678 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z394 70),(R (R Z4538 u32 32) u96 96),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1282 u90 90),(R (R Z5729 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,Z7100,Z2171,Z2171⟩,⟨(R u63 Z3125 63),(R Z7787 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4890,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,Z5868,Z1481,Z1481⟩,⟨(R u102 Z2379 102),(R (R Z7235 u52 52) u116 116),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z793 79),(R (R Z5247 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1815 u100 100),(R (R Z6482 u52 52) u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2575 113),(R (R Z7450 u52 52) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3885,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1076,(R (R Z5463 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2083,(R (R Z6761 u52 52) u116 116),Z2083,Z2083⟩,⟨Z2990,(R (R Z7702 u52 52) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z452 65),Z4668,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1300,(R (R Z5746 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2204,(R Z7132 u108 108),Z2204,Z2204⟩,⟨Z3194,(R Z7826 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z695 u6 6),Z5072,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1517,Z6126,Z1517,Z1517⟩,⟨Z2401,(R Z7255 u118 118),Z2401,Z2401⟩,Z3412⟩,⟨⟨Z889,Z5297,Z889,Z889⟩,⟨Z1886,Z6543,Z1886,Z1886⟩,⟨(R u49 Z2719 49),(R (R Z7575 u52 52) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z911 u90 90),Z5306,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1897,Z6554,Z1897,Z1897⟩,⟨(R Z2750 u118 118),(R Z7583 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4007 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1085,(R Z5520 u90 90),Z1085,Z1085⟩,⟨Z2109,(R Z6791 u118 118),Z2109,Z2109⟩,⟨Z3003,(R Z7713 u108 108),Z3003,Z3003⟩⟩,⟨⟨Z477,Z4696,Z477,Z477⟩,⟨Z1305,(R (R Z5751 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2236 u108 108),(R Z7140 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3200,(R Z7833 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z704,(R (R Z5091 u32 32) u96 96),Z704,Z704⟩,⟨Z1534,(R Z6150 u108 108),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7269 u52 52) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,(R Z5337 u90 90),Z964,Z964⟩,⟨(R u102 (R u70 Z1965 70) 102),Z6603,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z7624 u52 52) u108 108) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R (R Z4270 u32 32) u96 96),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1174,(R Z5566 u90 90),Z1174,Z1174⟩,⟨Z2136,(R Z6867 u118 118),Z2136,Z2136⟩,⟨(R u127 Z3045 127),(R Z7732 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4795,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1371,Z5838,Z1371,Z1371⟩,⟨Z2312,(R Z7166 u108 108),Z2312,Z2312⟩,⟨(R u63 Z3234 63),(R (R (R Z7852 u52 52) u116 116) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5147 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,(R Z6214 u108 108),Z1659,Z1659⟩,⟨(R u49 Z2509 49),(R (R Z7304 u52 52) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,Z5399,Z999,Z999⟩,⟨Z2024,(R (R Z6664 u52 52) u116 116),Z2024,Z2024⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7650 u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4428 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R Z5607 u32 32) u96 96),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2152,(R Z7048 u108 108),Z2152,Z2152⟩,⟨(R Z3096 u52 52),(R Z7762 u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4854 u32 32) u96 96),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u76 Z1430 76),Z5857,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2355,Z7215,Z2355,Z2355⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z755 79),Z5191,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1771 36),(R (R Z6338 u52 52) u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2535 113),(R (R (R Z7389 u52 52) u108 108) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3868,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1057,(R Z5424 u90 90),Z1057,Z1057⟩,⟨(R u102 Z2058 102),(R (R Z6707 u52 52) u116 116),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2965,Z7684,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4546 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1289,(R (R Z5735 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2182,Z7111,Z2182,Z2182⟩,⟨(R u127 Z3152 127),(R (R (R Z7794 u52 52) u116 116) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4899,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1495,(R (R Z5942 u52 52) u116 116),Z1495,Z1495⟩,⟨Z2384,(R Z7243 u108 108),Z2384,Z2384⟩,(R u127 Z3295 127)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5262 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1823 36),Z6510,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2608 49),(R (R Z7471 u52 52) u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5311,Z917,Z917⟩,⟨(R u102 Z1906 102),(R (R Z6560 u52 52) u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2774 u38 38),(R Z7592 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u70 Z276 70),Z4038,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1094,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1094,Z1094⟩,⟨Z2115,Z6835,Z2115,Z2115⟩,⟨(R Z3013 u90 90),Z7717,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4757 u32 32) u96 96),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1310,Z5819,Z1310,Z1310⟩,⟨Z2241,(R Z7153 u108 108),Z2241,Z2241⟩,⟨Z3210,(R (R Z7837 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z709,(R Z5110 u90 90),Z709,Z709⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6158 u52 52) u116 116),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2454,Z7277,Z2454,Z2454⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R (R Z5365 u32 32) u96 96),Z969,Z969⟩,⟨Z1978,(R (R Z6619 u52 52) u116 116),Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R (R (R Z7630 u52 52) u116 116) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z4300,Z300,Z300⟩,⟨(R Z1180 u88 88),(R Z5573 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2140,(R (R (R Z6875 u52 52) u108 108) u116 116),Z2140,Z2140⟩,⟨(R u127 Z3056 127),Z7748,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4807,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,Z5842,Z1388,Z1388⟩,⟨Z2327,(R (R (R Z7170 u52 52) u116 116) u118 118),Z2327,Z2327⟩,(R u63 Z3240 63)⟩,⟨⟨(R u79 Z742 79),Z5177,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6223 u52 52) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),(R (R Z7350 u52 52) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3837,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5405,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2029,(R (R (R Z6680 u52 52) u108 108) u116 116),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z7665 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4524 u32 32) u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1236,(R (R Z5659 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2156,Z7052,Z2156,Z2156⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7766 u52 52) u116 116) u118 118),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4858 u32 32) u96 96),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1452,Z5861,Z1452,Z1452⟩,⟨Z2364,Z7221,Z2364,Z2364⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z762 15),(R Z5223 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z6411,Z1808,Z1808⟩,⟨Z2541,Z7413,Z2541,Z2541⟩,Z3596⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3876,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1064,(R (R Z5456 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2065,Z6742,Z2065,Z2065⟩,⟨Z2977,Z7691,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4552 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1293,(R (R Z5739 u32 32) u96 96),Z1293,Z1293⟩,⟨(R Z2186 u108 108),Z7121,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z7809 u52 52) u108 108) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5061,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,(R Z6011 u108 108),Z1500,Z1500⟩,⟨(R u102 Z2389 102),Z7247,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3325⟩,⟨⟨Z864,(R (R Z5266 u32 32) u96 96),Z864,Z864⟩,⟨(R u36 Z1831 36),(R (R Z6524 u52 52) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2635 113),(R (R Z7481 u108 108) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,Z5315,Z948,Z948⟩,⟨(R u102 Z1951 102),Z6571,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2779 u38 38),(R (R Z7602 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z4190,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u70 Z1119 70),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2122,(R (R Z6845 u52 52) u116 116),Z2122,Z2122⟩,⟨(R Z3017 u90 90),(R Z7723 u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4770 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1341,Z5825,Z1341,Z1341⟩,⟨Z2248,(R Z7158 u108 108),Z2248,Z2248⟩,⟨(R Z3224 u118 118),(R (R Z7844 u108 108) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z716,(R (R Z5127 u32 32) u96 96),Z716,Z716⟩,⟨(R Z1551 u90 90),Z6166,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2477,(R (R (R Z7284 u52 52) u108 108) u116 116),Z2477,Z2477⟩,Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3773,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z973,(R (R Z5369 u32 32) u96 96),Z973,Z973⟩,⟨Z2002,Z6639,Z2002,Z2002⟩,⟨(R u24 Z2863 24),Z7639,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4326 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1186 24),(R Z5583 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2144,(R (R (R Z6881 u52 52) u116 116) u118 118),Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R Z7754 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4821 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,Z5846,Z1393,Z1393⟩,⟨Z2344,(R Z7183 u108 108),Z2344,Z2344⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z746 79),Z5182,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6282 u52 52) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),(R (R Z7359 u52 52) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z5412,Z1023,Z1023⟩,⟨(R u36 Z2037 36),(R (R Z6691 u52 52) u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),(R Z7673 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z386,(R (R Z4532 u32 32) u96 96),Z386,Z386⟩,⟨Z1274,Z5683,Z1274,Z1274⟩,⟨Z2168,Z7095,Z2168,Z2168⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7779 u52 52) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z620 15),Z4880,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1478,Z5865,Z1478,Z1478⟩,⟨(R u102 Z2376 102),Z7227,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z788 79),(R Z5232 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),(R (R Z6438 u52 52) u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),(R Z7442 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3881,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1072,(R (R Z5460 u32 32) u96 96),Z1072,Z1072⟩,⟨(R u102 Z2072 102),Z6755,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2983,Z7696,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z447 65),Z4652,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1297,(R (R Z5743 u32 32) u96 96),Z1297,Z1297⟩,⟨Z2191,(R Z7126 u118 118),Z2191,Z2191⟩,⟨Z3175,(R Z7823 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z692 u6 6),Z5069,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1508,Z6102,Z1508,Z1508⟩,⟨Z2393,(R Z7252 u108 108),Z2393,Z2393⟩,Z3392⟩,⟨⟨Z886,Z5292,Z886,Z886⟩,⟨(R (R u36 Z1843 36) u52 52),Z6538,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u49 Z2705 49),Z7568,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,(R (R (R Z5329 u32 32) u90 90) u96 96),Z952,Z952⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6587,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u63 Z2826 63),(R (R Z7615 u52 52) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z287 70),(R (R Z4211 u32 32) u96 96),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1155,(R Z5559 u90 90),Z1155,Z1155⟩,⟨Z2131,(R Z6854 u118 118),Z2131,Z2131⟩,⟨(R u63 Z3024 63),(R Z7728 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z500 76),Z4781,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1364,Z5830,Z1364,Z1364⟩,⟨(R u36 Z2256 36),Z7162,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3228 u118 118),(R (R Z7848 u108 108) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5143 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6190,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2502 u108 108),(R (R (R Z7290 u52 52) u116 116) u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3813,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z982 24),Z5393,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2013,(R Z6647 u118 118),Z2013,Z2013⟩,⟨(R (R Z2906 u116 116) u118 118),Z7646,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1194 24),(R (R Z5602 u32 32) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2148,Z7042,Z2148,Z2148⟩,⟨(R Z3092 u52 52),Z7758,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4838 u32 32) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1403,Z5853,Z1403,Z1403⟩,⟨Z2349,Z7195,Z2349,Z2349⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z751 79),Z5186,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1756 102),Z6311,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2531 113),(R (R Z7380 u52 52) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1048,Z5416,Z1048,Z1048⟩,⟨(R u36 Z2047 36),(R (R (R Z6702 u52 52) u116 116) u118 118),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2955 113),(R (R (R Z7679 u52 52) u108 108) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z397,(R (R Z4540 u32 32) u96 96),Z397,Z397⟩,⟨(R Z1283 u90 90),(R (R Z5730 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2172,(R Z7102 u108 108),Z2172,Z2172⟩,⟨(R u63 Z3127 63),(R (R (R Z7788 u52 52) u108 108) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4894,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,Z5869,Z1482,Z1482⟩,⟨Z2380,(R Z7236 u118 118),Z2380,Z2380⟩,(R u63 Z3272 63)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5255,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R (R Z6483 u52 52) u116 116),Z1817,Z1817⟩,⟨(R u113 Z2576 113),(R Z7451 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3886,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1077 24),Z5486,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2084,(R Z6774 u108 108),Z2084,Z2084⟩,⟨Z2992,(R Z7703 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z455,Z4678,Z455,Z455⟩,⟨Z1301,(R (R Z5747 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2205,Z7133,Z2205,Z2205⟩,⟨Z3195,(R (R Z7827 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R Z696 u6 6),(R Z5074 u90 90),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1518,Z6130,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7256,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3417⟩,⟨⟨Z902,Z5299,Z902,Z902⟩,⟨(R Z1892 u38 38),Z6546,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),(R Z7576 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z913,Z5307,Z913,Z913⟩,⟨(R u102 Z1899 102),Z6555,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,Z7584,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4008 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1087 24),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2110,Z6808,Z2110,Z2110⟩,⟨Z3005,Z7714,Z3005,Z3005⟩⟩,⟨⟨Z478,Z4710,Z478,Z478⟩,⟨Z1306,(R (R Z5752 u32 32) u96 96),Z1306,Z1306⟩,⟨(R Z2237 u108 108),(R (R Z7142 u52 52) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3201,(R (R (R Z7834 u52 52) u108 108) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u70 Z705 70),Z5099,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1535,(R Z6151 u108 108),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7273 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z965,(R Z5339 u90 90),Z965,Z965⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z6610 u108 108),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u127 Z2846 127),(R Z7626 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R (R Z4272 u32 32) u96 96),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨(R Z1176 u88 88),(R Z5568 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2137,(R Z6869 u108 108),Z2137,Z2137⟩,⟨(R u127 Z3049 127),(R (R Z7738 u52 52) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4796,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1375,Z5839,Z1375,Z1375⟩,⟨Z2318,(R (R Z7167 u52 52) u116 116),Z2318,Z2318⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z734 15),Z5168,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6218,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z7322,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,Z5401,Z1004,Z1004⟩,⟨Z2025,(R Z6675 u108 108),Z2025,Z2025⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7651,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z349,(R (R Z4470 u32 32) u96 96),Z349,Z349⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R Z5656 u32 32) u96 96),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2153,Z7049,Z2153,Z2153⟩,⟨(R Z3097 u52 52),(R (R Z7763 u52 52) u116 116),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4855 u32 32) u96 96),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u76 Z1440 76),Z5858,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2358,Z7216,Z2358,Z2358⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z757 79),Z5192,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1772 36),(R (R Z6339 u52 52) u116 116),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2537 113),(R (R Z7392 u52 52) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3589⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3873,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1058,(R Z5430 u90 90),Z1058,Z1058⟩,⟨(R u102 Z2059 102),(R (R Z6708 u52 52) u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2969,(R (R (R Z7685 u52 52) u116 116) u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4547 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1290,(R (R Z5736 u32 32) u96 96),Z1290,Z1290⟩,⟨(R Z2183 u108 108),(R (R Z7115 u52 52) u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z7795 u52 52) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4900,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1496,Z5962,Z1496,Z1496⟩,⟨(R u102 Z2385 102),Z7244,(R u102 Z2385 102),(R u102 Z2385 102)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5263 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1825 36),Z6518,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2632 113),(R Z7472 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z5312,Z922,Z922⟩,⟨Z1911,(R Z6562 u118 118),Z1911,Z1911⟩,⟨(R Z2776 u38 38),(R (R Z7594 u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R Z4134 u90 90),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1107,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1107,Z1107⟩,⟨Z2116,(R (R Z6836 u52 52) u116 116),Z2116,Z2116⟩,⟨(R Z3014 u90 90),(R Z7718 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z483 u12 12),Z4763,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1311,Z5820,Z1311,Z1311⟩,⟨Z2243,Z7154,Z2243,Z2243⟩,⟨Z3215,Z7839,Z3215,Z3215⟩⟩,⟨⟨(R u70 Z711 70),(R Z5111 u90 90),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z6159 u52 52) u116 116),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2465,(R Z7278 u108 108),Z2465,Z2465⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R (R Z5366 u32 32) u96 96),Z970,Z970⟩,⟨Z1989,(R (R Z6620 u52 52) u116 116),Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R (R Z7631 u52 52) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4302,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R Z5576 u90 90),Z1181,Z1181⟩,⟨Z2141,(R (R Z6876 u108 108) u118 118),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z7749 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4810,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,Z5843,Z1389,Z1389⟩,⟨Z2328,(R (R Z7171 u52 52) u116 116),Z2328,Z2328⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z743 79),Z5178,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6224 u52 52) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7351 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5406,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2030,(R (R Z6682 u108 108) u118 118),Z2030,Z2030⟩,⟨Z2935,(R Z7668 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4526 u32 32) u96 96),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1248,(R (R Z5660 u32 32) u96 96),Z1248,Z1248⟩,⟨Z2159,Z7058,Z2159,Z2159⟩,⟨(R Z3119 u116 116),(R (R Z7767 u52 52) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4876,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1468,Z5862,Z1468,Z1468⟩,⟨Z2367,(R Z7222 u108 108),Z2367,Z2367⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,Z6423,Z1809,Z1809⟩,⟨(R u49 Z2546 49),(R Z7432 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3878,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1065,(R (R Z5457 u32 32) u96 96),Z1065,Z1065⟩,⟨Z2066,(R Z6743 u108 108),Z2066,Z2066⟩,⟨Z2978,(R Z7692 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z4634,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1294,(R (R Z5740 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2187,(R Z7123 u108 108),Z2187,Z2187⟩,⟨(R u127 Z3164 127),(R (R Z7812 u52 52) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R (R Z5062 u32 32) u96 96),Z669,Z669⟩,⟨Z1505,(R (R Z6018 u52 52) u116 116),Z1505,Z1505⟩,⟨Z2390,Z7248,Z2390,Z2390⟩,Z3326⟩,⟨⟨Z875,(R (R Z5267 u32 32) u96 96),Z875,Z875⟩,⟨(R u36 Z1833 36),(R Z6526 u118 118),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2636 113),(R (R (R Z7486 u52 52) u116 116) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,(R (R Z5316 u32 32) u96 96),Z949,Z949⟩,⟨(R u102 Z1952 102),Z6575,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2806,(R (R Z7609 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u70 Z284 70),(R Z4198 u90 90),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R (R Z5539 u32 32) u90 90) u96 96),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2125,(R Z6846 u118 118),Z2125,Z2125⟩,⟨Z3018,(R (R (R Z7724 u52 52) u108 108) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4773 u32 32) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1343,Z5826,Z1343,Z1343⟩,⟨(R u36 Z2250 36),Z7159,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3225 u118 118),(R Z7845 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z5140 u32 32) u96 96),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6174,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2478,(R (R Z7285 u108 108) u118 118),Z2478,Z2478⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z975 24),(R (R Z5370 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2004,(R (R Z6642 u52 52) u116 116),Z2004,Z2004⟩,⟨(R u24 Z2874 24),(R (R Z7640 u52 52) u116 116),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4328 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1188 24),(R (R Z5587 u32 32) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2145,(R (R Z6882 u52 52) u116 116),Z2145,Z2145⟩,⟨Z3068,Z7755,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z593 76),(R Z4822 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1394,Z5848,Z1394,Z1394⟩,⟨Z2345,(R (R Z7185 u52 52) u116 116),Z2345,Z2345⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z747 79),Z5183,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z6298,Z1712,Z1712⟩,⟨(R u113 Z2528 113),(R Z7360 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5413,Z1025,Z1025⟩,⟨Z2038,(R (R Z6692 u52 52) u116 116),Z2038,Z2038⟩,⟨(R u113 Z2947 113),Z7674,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4534 u32 32) u96 96),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1277,(R (R Z5726 u32 32) u96 96),Z1277,Z1277⟩,⟨Z2169,Z7096,Z2169,Z2169⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7780 u118 118),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4884,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,Z5866,Z1479,Z1479⟩,⟨Z2377,Z7228,Z2377,Z2377⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5234 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1813 u100 100),(R (R Z6440 u52 52) u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2550 49),Z7443,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3633⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3882,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1074,(R (R Z5461 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2076,Z6757,Z2076,Z2076⟩,⟨Z2984,(R Z7700 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z449 65),Z4654,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1298,(R (R Z5744 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2193,Z7127,Z2193,Z2193⟩,⟨Z3177,(R (R (R Z7824 u52 52) u108 108) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R Z693 u6 6),Z5070,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1509,Z6110,Z1509,Z1509⟩,⟨(R u102 Z2394 102),Z7253,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3393⟩,⟨⟨Z887,Z5294,Z887,Z887⟩,⟨(R (R u36 Z1844 36) u52 52),Z6539,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u49 Z2706 49),Z7571,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,(R Z5333 u90 90),Z953,Z953⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R Z6590 u52 52) u116 116),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z2834 127),Z7617,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R (R Z4212 u32 32) u96 96),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1167,(R Z5562 u90 90),Z1167,Z1167⟩,⟨Z2133,(R (R Z6860 u52 52) u116 116),Z2133,Z2133⟩,⟨(R u63 Z3025 63),Z7729,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4788 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1366,Z5831,Z1366,Z1366⟩,⟨(R u36 Z2259 36),(R Z7163 u108 108),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3229 u118 118),(R (R (R Z7849 u52 52) u116 116) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5144 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6194,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u108 108),(R (R Z7291 u52 52) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3816,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z984,Z5394,Z984,Z984⟩,⟨Z2015,(R Z6655 u108 108),Z2015,Z2015⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7647 u108 108),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4402 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1195 24),(R (R Z5604 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2149,Z7043,Z2149,Z2149⟩,⟨(R Z3093 u52 52),(R Z7759 u108 108),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4851 u32 32) u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1409,Z5854,Z1409,Z1409⟩,⟨Z2351,(R Z7197 u108 108),Z2351,Z2351⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z752 79),Z5187,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1762 u100 100),Z6318,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),(R Z7381 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,Z5417,Z1051,Z1051⟩,⟨(R u36 Z2048 36),(R (R (R Z6703 u52 52) u116 116) u118 118),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2956 113),(R Z7681 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4542 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1285 u90 90),(R (R Z5732 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2179,(R (R Z7104 u52 52) u116 116),Z2179,Z2179⟩,⟨(R u63 Z3128 63),(R (R Z7789 u108 108) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4896,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,Z5870,Z1490,Z1490⟩,⟨Z2381,Z7237,Z2381,Z2381⟩,(R u127 Z3291 127)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5257,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1819 36),(R (R Z6484 u52 52) u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2577 113),(R (R Z7458 u52 52) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z3930 u32 32) u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1078 24),Z5499,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2104,(R (R Z6776 u52 52) u116 116),Z2104,Z2104⟩,⟨Z2994,Z7708,Z2994,Z2994⟩⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨Z1302,(R (R Z5748 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2212,(R (R Z7134 u52 52) u116 116),Z2212,Z2212⟩,⟨Z3196,Z7829,Z3196,Z3196⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z5077 u32 32) u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1519,Z6131,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7258,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3418⟩,⟨⟨Z903,Z5301,Z903,Z903⟩,⟨(R Z1893 u38 38),Z6547,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z7577,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33845 ok33845)
