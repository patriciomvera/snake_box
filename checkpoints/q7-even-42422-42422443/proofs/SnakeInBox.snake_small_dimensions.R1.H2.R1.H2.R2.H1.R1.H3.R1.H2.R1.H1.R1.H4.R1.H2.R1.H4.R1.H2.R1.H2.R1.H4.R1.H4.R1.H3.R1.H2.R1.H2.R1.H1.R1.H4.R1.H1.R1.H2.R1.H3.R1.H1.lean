import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s30710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 7969876226739257507860) (lf 57349)) (node (lf 303139) (lf 1135020368882270286) (lf 972891875701358672) (lf 303139)) (node (lf 1663051) (lf 131953878499386) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 1004406082942500914) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122439) (lf 3195245) (lf 891802893958037540) (lf 1122439)) (node (lf 1433647) (lf 8855256889685120040976) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 131956428636256) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541456) (lf 972885278027612228) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 8117540263416377835562) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 117658213859356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1004406080123928584) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255332443) (lf 972892974609006674) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 7969876248729490063420) (lf 14698111123)) (node (lf 8389107757) (lf 8855392013067104190508) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1004403882979688484) (lf 16980386013) (lf 16980386013)) (node (lf 17248952513) (lf 8117414143935113560072) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1204359) (lf 3293515) (lf 990873289667346452) (lf 1204359)) (node (lf 10847144912192639614982) (lf 1080981571400237142) (lf 7785513064) (lf 10847144912192639614982)) (node (lf 1663173) (lf 131954281152576) (lf 1663173) (lf 1663173)) (node (lf 13282196226605860044900) (lf 860290895269298232) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187979) (lf 3539321) (lf 990882085223497764) (lf 1187979)) (node (lf 7583686701) (lf 9298023783451228373008) (lf 7583686701) (lf 7583686701)) (node (lf 8929206032956583854226) (lf 9298167932724164952142) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 936857586962661446) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 1116978477548199964) (lf 7969876243231931924530) (lf 954848892909928580)) (node (lf 66524816023607) (lf 8855419025868775440412) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564384981) (lf 105012488208392) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419804) (lf 122610042863704) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805813397) (lf 981891933633462330) (lf 936852084371357756) (lf 10805813397)) (node (lf 1135012671898615964) (lf 8855256906177794457646) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1843297) (lf 1004421475165995044) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 6567779561946705330196) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122437) (lf 3490135) (lf 6936777502612443775012) (lf 1122437)) (node (lf 12349390984) (lf 1117024659922944112) (lf 12349390984) (lf 12349390984)) (node (lf 114912858300615) (lf 9150548936441364922432) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 101162318291000) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301739535) (lf 119857706909763) (lf 846767996659007526) (lf 5301739535)) (node (lf 1089973376620322978) (lf 9298113855443775946768) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48933972254741) (lf 9150566962934502342742) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130803) (lf 1004417079669555274) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563860629) (lf 963877534184423468) (lf 7674692312553558081592) (lf 14563860629)) (node (lf 94902964506261946789871642) (lf 9297942734051098345516) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733439179) (lf 882786897200971796) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 12818743400) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 1116998268757737507) (lf 7969903274725300846660) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 138550143057966) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 860290894061338662) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 747678909788897300) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 7674692301558441803812) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 7822194185559232315408) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 138552290541646) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040943791) (lf 103361341546556) (lf 16040943791) (lf 16040943791))) (node (node (lf 5436088337) (lf 954870333050617872) (lf 7969822195638356869162) (lf 5436088337)) (node (lf 7852236857) (lf 95667980976156) (lf 7852236857) (lf 7852236857)) (node (lf 121510330671253) (lf 122606687084582) (lf 121510330671253) (lf 121510330671253)) (node (lf 66527500640313) (lf 972891875097378896) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 972878684649324680) (lf 963877534318641198) (lf 936849884542795832) (lf 972878684649324680)) (node (lf 35738222026797) (lf 8855301941074556616748) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 105013293416468) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 738665112927502344) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830097) (lf 16643981347) (lf 936857581392625734) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 123157516910646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892515) (lf 860290894329774122) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 7674674278363839266836) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3227973) (lf 891794097865015316) (lf 548869)) (node (lf 1351843) (lf 981901280086278228) (lf 114356457898064) (lf 1351843)) (node (lf 12175328513094792527882) (lf 8265096210403906191418) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1892455) (lf 1004411580500721714) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3342701) (lf 909817291930681380) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 7822257235954015617040) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222074355730) (lf 138554572243056) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541456) (lf 1004423676336767044) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161436819) (lf 10940022812) (lf 93465736970282) (lf 14161436819)) (node (lf 101717107957911) (lf 136349911810076) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 891817738707189768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 115455701016658) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 1135007172595253302) (lf 882808888842813500) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 9150548925446248644652) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053717661) (lf 882795693293994020) (lf 139103053717661) (lf 139103053717661)) (node (lf 3219847) (lf 882780300735184904) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3490127) (lf 6936723459416915230756) (lf 1335435)) (node (lf 12282290311) (lf 1008926176385433690) (lf 12282290311) (lf 12282290311)) (node (lf 1810629) (lf 7896134310629814681664) (lf 1810629) (lf 1810629)) (node (lf 1925227) (lf 1004411580903374904) (lf 1925227) (lf 1925227))) (node (node (lf 10537279621) (lf 3391869) (lf 90167738990628) (lf 10537279621)) (node (lf 4362444817) (lf 119856431841296) (lf 4362444817) (lf 4362444817)) (node (lf 64327403610195) (lf 9298122900026426048596) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329415253) (lf 990900776048754758) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 909824989048946738) (lf 5838921751)) (node (lf 136902151184567) (lf 9150593952646429409308) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 738671709124853780) (lf 15101272277) (lf 15101272277)) (node (lf 114852675792886373586534460) (lf 118755041148991) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684861589) (lf 1116999922454822970) (lf 972880880585080892) (lf 12684861589)) (node (lf 516143) (lf 7600923345159537033262) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537232) (lf 105014367158308) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3391773) (lf 7305649324896429572116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1220741) (lf 3359067) (lf 7969795170742057713700) (lf 1220741)) (node (lf 90068884478223274941366282) (lf 1135043458626453624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 8855446067257749012544) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314407980) (lf 882810542942093372) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956875) (lf 878296495001272336) (lf 882796794214907942) (lf 9731956875)) (node (lf 4094107699) (lf 8265123208911926280208) (lf 4094107699) (lf 4094107699)) (node (lf 64327672045589) (lf 9298167937122211463254) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 990902975072010314) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805747849) (lf 1080958479508570156) (lf 846777892263657528) (lf 10805747849)) (node (lf 103916399648939) (lf 9150404810258172526636) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 909808494965243924) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 7785513055) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 13826023502) (lf 936856481880997956) (lf 1564833)) (node (lf 565315) (lf 9298140893534214635566) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1004413778718703654) (lf 843843) (lf 843843)) (node (lf 3227943) (lf 6789203541226405904404) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 846766896878944292) (lf 13355835527)) (node (lf 7315234859) (lf 9297933711458680799248) (lf 7315234859) (lf 7315234859)) (node (lf 14027448465) (lf 131955623329876) (lf 14027448465) (lf 14027448465)) (node (lf 8855513644349823500462) (lf 891820491177246788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715081) (lf 981891930814890000) (lf 7674692304856976687146) (lf 10805715081)) (node (lf 4093943829) (lf 100066027552796) (lf 4093943829) (lf 4093943829)) (node (lf 972894631594852500) (lf 666607518017028104) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 113643749955258445145505848) (lf 1004423677142073424) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378259) (lf 1116999921649516590) (lf 945857084602859576) (lf 1946378259)) (node (lf 4094124061) (lf 116559775957036) (lf 4094124061) (lf 4094124061)) (node (lf 12839492374438441861148) (lf 81371108990996) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034753) (lf 6936741458422261956616) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830161) (lf 954876383787122766) (lf 945864781184254022) (lf 6509830161)) (node (lf 1026937276495052932) (lf 8265096208204882935862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 1004417077522071594) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 828743702276407316) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 936830093333495828) (lf 286731)) (node (lf 1351717) (lf 1080980471888609364) (lf 972892976018292818) (lf 1351717)) (node (lf 14698504331) (lf 9150593969139103825978) (lf 14698504331) (lf 14698504331)) (node (lf 6912794663) (lf 972882534818578482) (lf 6912794663) (lf 6912794663))) (node (node (lf 1400971) (lf 3277173) (lf 936838889694953508) (lf 1400971)) (node (lf 131403384938639) (lf 9150422809263519252496) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 8265096221399022469198) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 107764958199876) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946329093) (lf 954870333855924252) (lf 7674674294856513683506) (lf 1946329093)) (node (lf 7010591510958326464662) (lf 8043735265026314502172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 1004421473286946824) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250203) (lf 115456506216511) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164982626875818004) (lf 13087752250) (lf 891816087560699964) (lf 10478164982626875818004)) (node (lf 106115557073053) (lf 9150566939844758159404) (lf 106115557073053) (lf 106115557073053)) (node (lf 794719) (lf 909832139095752740) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 936823496263729160) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 8117315080136474017828) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1135026963804553306) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806795) (lf 7896161332227578953792) (lf 61028331806795) (lf 61028331806795)) (node (lf 7181262891) (lf 1004418177973239864) (lf 7181262891) (lf 7181262891))) (node (node (lf 1286289) (lf 3539325) (lf 801732000922091558) (lf 1286289)) (node (lf 1369155862459154448) (lf 138548129792016) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 51132995624981) (lf 9298140914424935563348) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131093) (lf 108864469827654) (lf 8121131093) (lf 8121131093))) (node (node (lf 1761431) (lf 837764099630121004) (lf 936846586813218866) (lf 1761431)) (node (lf 1581241) (lf 9298275991627431346204) (lf 1581241) (lf 1581241)) (node (lf 1794139) (lf 860280997248581652) (lf 1794139) (lf 1794139)) (node (lf 139104999932092) (lf 122610311299164) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 8117414157133615939732) (lf 12886237248) (lf 990895279363031100) (lf 8117414157133615939732)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 106390194929471083827036192) (lf 90167202013220) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3359007) (lf 8117306064141126238228) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3178845) (lf 7674674287159932289060) (lf 13221666949)) (node (lf 129204361732267) (lf 7600761199080276983824) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 9298239982621621616704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 1004417078730031164) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 878304191582781456) (lf 945847188998209574) (lf 11745222795)) (node (lf 4094058533) (lf 9298167898639304491024) (lf 4094058533) (lf 4094058533)) (node (lf 119311307530437) (lf 9298167939321234718810) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 122609103339594) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563844233) (lf 1135001675037114412) (lf 882806689014251576) (lf 14563844233)) (node (lf 102816351084699) (lf 8855274919476792344620) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817045) (lf 945860935041040404) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023647) (lf 6789068426640514777096) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 14362894422) (lf 945863681672626244) (lf 1564827)) (node (lf 1614019) (lf 102266795671606) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1004423674323501094) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 7674647256766074994708) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7748515306650433257508) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 7895990169053459496976) (lf 7315234853) (lf 7315234853)) (node (lf 15101206673) (lf 123159664394326) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913489) (lf 909834883244310596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 1080971122617221136) (lf 846770195682263082) (lf 1204243)) (node (lf 11363716799950966112292) (lf 8855274910680699322396) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 48934106587207) (lf 1004392885984198664) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905708208312) (lf 114362027966544) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3959644179) (lf 12215148598) (lf 972878682367131704) (lf 3959644179)) (node (lf 68723570860061) (lf 131952938975276) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853205) (lf 122605479559188) (lf 14832853205) (lf 14832853205)) (node (lf 17249050873) (lf 801715508247674888) (lf 17249050873) (lf 17249050873))) (node (node (lf 12953329821) (lf 981897981551394894) (lf 936859780147445834) (lf 12953329821)) (node (lf 12027736546106338197510) (lf 9150593966940080570422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315726437) (lf 122606955855914) (lf 7315726437) (lf 7315726437)) (node (lf 3440955) (lf 7453331363877431509012) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 945837293393559572) (lf 1204357)) (node (lf 15369281669) (lf 1135023667417153620) (lf 990910673062690904) (lf 15369281669)) (node (lf 14027415749) (lf 116561118134336) (lf 14027415749) (lf 14027415749)) (node (lf 16577781927) (lf 105015306715186) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 3408249) (lf 8117540260117842952228) (lf 13624369291)) (node (lf 1071961176664227982) (lf 8043645186436697161744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 9150548944137946316878) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 107759924928580) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 981891931620196380) (lf 7674692309255023198258) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 8043744272225569259548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498068) (lf 74773770788872) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727329366109) (lf 990910678095855704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361557) (lf 954870335869190202) (lf 7969930291925018607676) (lf 10537361557)) (node (lf 864795044787617948) (lf 9298167914032467279916) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1843423) (lf 1004417077119418404) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 990866692060708872) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 7969759141945038684196) (lf 4630585349)) (node (lf 12416491657) (lf 1117015865977405536) (lf 12416491657) (lf 12416491657)) (node (lf 43435743043599) (lf 9150539929242110165056) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 1004423675531460664) (lf 15772246187) (lf 15772246187))) (node (node (lf 1417373) (lf 3441023) (lf 7453331373773036159014) (lf 1417373)) (node (lf 133603213631667) (lf 8043735258429244735504) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076869) (lf 9298239993616737894484) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 108859436556358) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 11544059948) (lf 97864320352306) (lf 14429642887)) (node (lf 1531963) (lf 95669054717996) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 1004403881905946644) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007679) (lf 122610311397468) (lf 1007679) (lf 1007679))) (node (node (lf 221199) (lf 963875884313002048) (lf 103361878523964) (lf 221199)) (node (lf 106115557171361) (lf 119858445107246) (lf 106115557171361) (lf 106115557171361)) (node (lf 8302034753247350751392) (lf 122606553301028) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178789) (lf 6789149498030877360148) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 828752499174735908) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 6715389541134645952528) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412305) (lf 119860592590926) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194343) (lf 1004423675799896124) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 13087408144) (lf 91267250618406) (lf 13892968591)) (node (lf 7852154917) (lf 94568469331996) (lf 7852154917) (lf 7852154917)) (node (lf 117112149942421) (lf 9298240000213807661152) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077785) (lf 111058459811914) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139145) (lf 11678277678) (lf 7969903268128231079992) (lf 14564139145)) (node (lf 9224227824150619963546) (lf 7600923344060025405484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 972858889748545556) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445859000902036996286) (lf 6567779555349635563528) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 15033720928) (lf 107759388131396) (lf 1826967)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 122606687518758) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 6936804515414115024916) (lf 3211569) (lf 3211569)))) (node (node (node (lf 145136138895364) (lf 3260777) (lf 882795694166409252) (lf 145136138895364)) (node (lf 11611234469) (lf 7084369458605781860368) (lf 11611234469) (lf 11611234469)) (node (lf 1728595) (lf 123159932829786) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 1004417079266902084) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570256915) (lf 1135014318145765392) (lf 891806191956049962) (lf 5570256915)) (node (lf 30239992635415) (lf 8855301932278463594524) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1004400582565707784) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615731) (lf 114362028032080) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361547) (lf 954863187500105782) (lf 101162855235640) (lf 10537361547)) (node (lf 35738221912093) (lf 9150512896649229615148) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853149) (lf 1004396186398179364) (lf 14832853149) (lf 14832853149)) (node (lf 17249018097) (lf 7231970428395444469768) (lf 17249018097) (lf 17249018097))) (node (node (lf 1843361) (lf 1080977171206242382) (lf 972888577971781706) (lf 1843361)) (node (lf 963883583311200390) (lf 8855301948771138011194) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852630117) (lf 105014769909802) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 846758100785922068) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 882786898073387028) (lf 90117)) (node (lf 319523) (lf 963886879429279828) (lf 972891875969794128) (lf 319523)) (node (lf 50033081278475) (lf 136351925076026) (lf 50033081278475) (lf 50033081278475)) (node (lf 6778560549) (lf 882810542271004722) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907717) (lf 3244397) (lf 7674755351953225105444) (lf 9731907717)) (node (lf 3154468903) (lf 9150404794865009737744) (lf 3154468903) (lf 3154468903)) (node (lf 102157552558725185994768402) (lf 136354475212896) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17181843694) (lf 1004421477313478724) (lf 17181843694) (lf 17181843694))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 972870985248866346) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 119857237147676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 882810539452432392) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 1004421478253002834) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 8117450201319434911804) (lf 12550627467)) (node (lf 8389107741) (lf 9150539918246993887276) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 860290893927120932) (lf 15101304989) (lf 15101304989)) (node (lf 17248821441) (lf 846751503716155400) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335431) (lf 3342667) (lf 81371109064724) (lf 1335431)) (node (lf 12282355879) (lf 1117010368419266646) (lf 12282355879) (lf 12282355879)) (node (lf 1810635) (lf 136352327729216) (lf 1810635) (lf 1810635)) (node (lf 1621357445551800420) (lf 1004406083345154104) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11611119755) (lf 3187075) (lf 990882085760368676) (lf 11611119755)) (node (lf 4362461201) (lf 113259361976336) (lf 4362461201) (lf 4362461201)) (node (lf 8929206034056095482002) (lf 9298239990318203011150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1126035163082014898) (lf 1004417079401119814) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1237015) (lf 1116978477548462108) (lf 882803390747803698) (lf 1237015)) (node (lf 8120705081) (lf 9150566931048665137180) (lf 8120705081) (lf 8120705081)) (node (lf 15101272279) (lf 74774576095240) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672658419772) (lf 118760074477656) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638229) (lf 1008913531397734458) (lf 945859283089244220) (lf 103914654638229)) (node (lf 532543) (lf 102266258800686) (lf 532543) (lf 532543)) (node (lf 53332555800657) (lf 990896932388569124) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 6789140490831622602772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 7231925407792333471780) (lf 10000343173)) (node (lf 12349374600) (lf 1117024662070427760) (lf 12349374600) (lf 12349374600)) (node (lf 131405666967751) (lf 8265123235300205346880) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 122607895412792) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 734172510832263184) (lf 846767997195878438) (lf 5301723147)) (node (lf 1089971177395601554) (lf 8043744265628499492880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327403610133) (lf 9298140915524447191126) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130791) (lf 945866978798223434) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376969) (lf 981891932693938220) (lf 7969840217733447778360) (lf 12416376969)) (node (lf 94905178124558541550665770) (lf 7084369473998944649260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 120410684874907) (lf 1004410478975811604) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 7785480287) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 1116998271643877440) (lf 8117477227315245695044) (lf 1319067)) (node (lf 9445602264933595545760) (lf 8855364992568851546158) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876645) (lf 1004406082137194534) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 6789167512429386874900) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 7748479277853414228004) (lf 11208302727)) (node (lf 1417261) (lf 7895981161854204739600) (lf 1417261) (lf 1417261)) (node (lf 1513271052884099088) (lf 117661971955796) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911055) (lf 122608163848252) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728584) (lf 963859940119330832) (lf 828755796904312874) (lf 10035389081661512728584)) (node (lf 3825508373) (lf 7600842270470639566876) (lf 3825508373) (lf 3825508373)) (node (lf 990910679573217476) (lf 122610042732607) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 113643749955258445950943320) (lf 1004421478118785104) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 972878685320429704) (lf 981891932828155950) (lf 936849884811231288) (lf 972878685320429704)) (node (lf 35738222026781) (lf 9150449846254446313516) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 81370840555540) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 738665113464373256) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346525) (lf 16644595832) (lf 936857581929496646) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 131953610063926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 1004406082405629994) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 7748461254658811691028) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3260741) (lf 7969903248337021779988) (lf 90119)) (node (lf 1368227) (lf 1008922875703066708) (lf 114356994768976) (lf 1368227)) (node (lf 12175328519691862294538) (lf 9150539925943575281722) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7047274567) (lf 909832140035276850) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3285391) (lf 7969930278730879074340) (lf 5033517067)) (node (lf 96218744414351) (lf 7896044212248988041232) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 138555109113976) (lf 120410953392339) (lf 120410953392339)) (node (lf 17181843664) (lf 107764958167108) (lf 17181843664) (lf 17181843664))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 93466273873962) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 138548935098396) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 1004411577682149384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 122609640210514) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 7674737350748855124028) (lf 1286173)) (node (lf 103916399599773) (lf 9298122878036193493036) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980353181) (lf 1004410480049553444) (lf 16980353181) (lf 16980353181)) (node (lf 3252619) (lf 891787500258377736) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3178833) (lf 7231871364596804927524) (lf 1597579)) (node (lf 15503646887) (lf 1080983768276009050) (lf 15503646887) (lf 15503646887)) (node (lf 120960239354052) (lf 8043708263219759530048) (lf 120960239354052) (lf 120960239354052)) (node (lf 7449976939) (lf 1004413779926663224) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611021445) (lf 3416479) (lf 6936741474914936373286) (lf 11611021445)) (node (lf 7583834157) (lf 123154966773776) (lf 7583834157) (lf 7583834157)) (node (lf 48933972369429) (lf 8265123246295321624660) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566579) (lf 1004423676470984774) (lf 8389566579) (lf 8389566579))) (node (node (lf 1237139) (lf 878297596391964716) (lf 7969930286427460468786) (lf 1237139)) (node (lf 1515703) (lf 9298167905236374257692) (lf 1515703) (lf 1515703)) (node (lf 16711885013) (lf 1004392886789505044) (lf 16711885013) (lf 16711885013)) (node (lf 140754468946140) (lf 118760074543192) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14832345237) (lf 1135009371618508858) (lf 972880880853516348) (lf 14832345237)) (node (lf 1581247) (lf 7822284274044454305838) (lf 1581247) (lf 1581247)) (node (lf 106389051217826615441096736) (lf 90166933577764) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440925) (lf 7674584206371291693076) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1351813) (lf 3391835) (lf 801730900605157412) (lf 1351813)) (node (lf 90068884532266470469812234) (lf 6420169578360718196752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 9150593972437638709312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590572) (lf 1004410481660166204) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956871) (lf 878297594512916496) (lf 891803992932794406) (lf 9731956871)) (node (lf 3825623077) (lf 9150566924451595370512) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 9298239994716249522262) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 1004423676739420234) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416458901) (lf 1080971124496269356) (lf 846777892800528440) (lf 12416458901)) (node (lf 103916399648923) (lf 7084387488397454164012) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 1004413777510744084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 14966227052) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 14228414548) (lf 936856482417868868) (lf 1826977)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1004417077253636134) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 6936777493816350752788) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 846766897147379748) (lf 11208417415)) (node (lf 59926403964965) (lf 7084333429808762830864) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353743) (lf 136353669906516) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385))) (node (node (lf 14026940553) (lf 1008895936393117712) (lf 7969840210036866383914) (lf 14026940553)) (node (lf 7852236837) (lf 9150404801462079504412) (lf 7852236837) (lf 7852236837)) (node (lf 990909030104334484) (lf 1004384089891045384) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200477912) (lf 114362027933776) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1946378251) (lf 1135014320159031342) (lf 8117540271112959230008) (lf 1946378251)) (node (lf 8389107771) (lf 117659287601196) (lf 8389107771) (lf 8389107771)) (node (lf 123709890978005) (lf 122605479493652) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657969249) (lf 765686710423339016) (lf 8657969249) (lf 8657969249))) (node (node (lf 6510092321) (lf 963883580894396494) (lf 972886378948526150) (lf 6510092321)) (node (lf 1630279) (lf 9150539923744552026166) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 972882534281707562) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 828743702544842772) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 936830093601931284) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1117009268907638868) (lf 990907374527807570) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 9150666026733141884986) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 1004421476105519154) (lf 16040911047) (lf 16040911047))) (node (node (lf 1663115) (lf 3309941) (lf 936838890231824420) (lf 1663115)) (node (lf 855780147877691534) (lf 105562780467216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 9298113889528636407886) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986896979) (lf 107759388057668) (lf 7986896979) (lf 7986896979))) (node (node (lf 5704491029) (lf 963859940924637212) (lf 7969822200036403380274) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 8265096193911231774748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 990866691188293640) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 115461539659858) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 927843788759089210) (lf 891816088097570876) (lf 85837127663781805736280084)) (node (lf 139101174472877) (lf 9298140892434703007788) (lf 139101174472877) (lf 139101174472877)) (node (lf 778331) (lf 1004413778584485924) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 936823496532164616) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3342673) (lf 747687705345048612) (lf 1089541)) (node (lf 12416508069) (lf 1135026965952036954) (lf 12416508069) (lf 12416508069)) (node (lf 61028331806791) (lf 8043735284817523802176) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943819) (lf 972882535221231672) (lf 16040943819) (lf 16040943819))) (node (node (lf 1417361) (lf 3359103) (lf 6936804525309719674918) (lf 1417361)) (node (lf 1466419) (lf 7896134284241535614992) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 9150593983432754987092) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 108858899685446) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282159251) (lf 878304193461829676) (lf 972875383832248370) (lf 12282159251)) (node (lf 16711688377) (lf 6715398563727063498796) (lf 16711688377) (lf 16711688377)) (node (lf 51133398278219) (lf 1004396185324437524) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468700348) (lf 120953527591004) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 270363) (lf 12885450816) (lf 990895279899902012) (lf 270363)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 122606553235492) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440927) (lf 738671709728833556) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3195229) (lf 7969822192339821985828) (lf 13221798021)) (node (lf 102815948431499) (lf 9150287701274697891856) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 9298276011418640646208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 1004418178241675324) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 990883184735125542) (lf 13892706443)) (node (lf 4094058517) (lf 9150666003643397701648) (lf 4094058517) (lf 4094058517)) (node (lf 119311307530389) (lf 9150666044325327929434) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 111063493083210) (lf 2039929) (lf 2039929))) (node (node (lf 14564139157) (lf 1135014320024813612) (lf 882806689819557944) (lf 14564139157)) (node (lf 7010609527555859234970) (lf 9150422824656682041388) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 945837291984273428) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 6936642379230459625480) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 14631067738) (lf 8117540277710028996676) (lf 1826971)) (node (lf 1630403) (lf 105565330604086) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 122606687420454) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 7969795161945964691476) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3178857) (lf 7969876235535350530084) (lf 1122313)) (node (lf 7315365933) (lf 8855220860888101011472) (lf 7315365933) (lf 7315365933)) (node (lf 16174948497) (lf 131955757547606) (lf 16174948497) (lf 16174948497)) (node (lf 7584211049) (lf 1004413780731969604) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422724115) (lf 1116982327450206224) (lf 846770196219133994) (lf 3422724115)) (node (lf 11363716799950966112276) (lf 9150422815860589019164) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 65426915254343) (lf 1004393985495842824) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153058410315055288) (lf 114356457824336) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3959644171) (lf 13087719478) (lf 990893080339775544) (lf 3959644171)) (node (lf 4362575917) (lf 136350985551916) (lf 4362575917) (lf 4362575917)) (node (lf 139103053766869) (lf 860278799299035172) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050865) (lf 6936804508817045258248) (lf 17249050865) (lf 17249050865))) (node (node (lf 15100813469) (lf 1008919577168183374) (lf 936859780952752202) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 105565599039546) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 105014769844266) (lf 7852597349) (lf 7852597349)) (node (lf 3506491) (lf 7674692292762348781588) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 8117540251321749930004) (lf 1335429)) (node (lf 1026915284114751620) (lf 981902379597906006) (lf 118755041312856) (lf 1026915284114751620)) (node (lf 14832771275) (lf 117660629778496) (lf 14832771275) (lf 14832771275)) (node (lf 15503777959) (lf 122607492759602) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3424633) (lf 972867686445547556) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 8265006115321614434320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 9298122896727891165262) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 122608700784708) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 1008913529384468508) (lf 7969840214434912895026) (lf 10537312389)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 1549291054346977364) (lf 122604674154504) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727329366077) (lf 990910671653404760) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186389) (lf 963872585778118714) (lf 8117504244514963456060) (lf 103914386186389)) (node (lf 1135012671898730668) (lf 9150666019036560490540) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1827035) (lf 1004418176631062564) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 990866692597579784) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 8117333094534983532580) (lf 2483200005)) (node (lf 101166211170440) (lf 1135030262339436640) (lf 101166211170440) (lf 101166211170440)) (node (lf 100949364644900102929465358) (lf 9298113881832055013440) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 105015709335608) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 774704907479498884) (lf 3506559) (lf 7674692302657953431590) (lf 774704907479498884)) (node (lf 133602945163411) (lf 8265096187314162008080) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672078421) (lf 9298276022413756923988) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147447) (lf 122608835002438) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 11543273516) (lf 97864320385074) (lf 14429905047)) (node (lf 33539064487979) (lf 7822203208151649861676) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072629275) (lf 860290892853379092) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138689183988937637950) (lf 12818677864) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 1008911880586788928) (lf 7969885260326791331908) (lf 778267)) (node (lf 141300197728441) (lf 123156980039726) (lf 141300197728441) (lf 141300197728441)) (node (lf 9445746397716005191840) (lf 860285396503117862) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195173) (lf 6936723450620822208532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 7231970443788607258660) (lf 4764917767)) (node (lf 8633913991695816810658) (lf 7084324422609508073488) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843434513) (lf 123159127523406) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 105015977771068) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 6936777505910978658346) (lf 7600842263877932630150)) (node (lf 7852154901) (lf 8855211860285916020764) (lf 7852154901) (lf 7852154901)) (node (lf 121510599237829) (lf 9298276029010826690656) (lf 121510599237829) (lf 121510599237829)) (node (lf 66528306077753) (lf 122609103437898) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 828750302433935496) (lf 13087653934) (lf 909828287583830072) (lf 828750302433935496)) (node (lf 9224227823600260169882) (lf 7822284272944942678060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 1004421474092253204) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 6936714436824497684488) (lf 2105473) (lf 2105473))) (node (node (lf 1564815) (lf 15033983072) (lf 107759925035076) (lf 1564815)) (node (lf 1459221260487139394) (lf 8855301946572114755638) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925351) (lf 860285396771553322) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 7231952420594004721684) (lf 3244337) (lf 3244337)))) (node (node (node (lf 145136608681988) (lf 3309929) (lf 882795694703280164) (lf 145136608681988)) (node (lf 12684992683) (lf 100065222246416) (lf 12684992683) (lf 12684992683)) (node (lf 50033618231379) (lf 131956025983066) (lf 50033618231379) (lf 50033618231379)) (node (lf 8657969261) (lf 945863686705791044) (lf 8657969261) (lf 8657969261))) (node (node (lf 10134659219) (lf 774708756574732316) (lf 936842187961401386) (lf 10134659219)) (node (lf 65424633258023) (lf 9150449837458353291292) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 860288693024784392) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615723) (lf 114356994695248) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550643867) (lf 954870335600754742) (lf 101162855268408) (lf 12550643867)) (node (lf 68723839311917) (lf 7896161321232462676012) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101305045) (lf 860285396368900132) (lf 15101305045) (lf 15101305045)) (node (lf 17249018081) (lf 7453331357280361742344) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329809) (lf 1080977173353726030) (lf 990902976481296458) (lf 12953329809)) (node (lf 1035941177349128326) (lf 9150449853951027707962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693637) (lf 122606955954218) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 846758101054357524) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 882786898610257940) (lf 155653)) (node (lf 352291) (lf 963886881576763476) (lf 972891876506665040) (lf 352291)) (node (lf 12175328519692063694914) (lf 138550948364346) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15369543845) (lf 1004410480989077554) (lf 15369543845) (lf 15369543845))) (node (node (lf 1122437) (lf 3260781) (lf 7969903257133114802212) (lf 1122437)) (node (lf 7449468971) (lf 7084387473004291375120) (lf 7449468971) (lf 7449468971)) (node (lf 102158438002440724053245970) (lf 138553498501216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175186128) (lf 990899682979577924) (lf 16175186128) (lf 16175186128))) (node (node (lf 12013756563) (lf 878304192388087836) (lf 972870985785737258) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 123155772080156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 882780300131205128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 990907373118521426) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 882808888037507132) (lf 14698111115)) (node (lf 68723570745373) (lf 9298113870836938735660) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353237) (lf 1004406082002976804) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 846751503984590856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3359055) (lf 81371645935636) (lf 1597575)) (node (lf 11745419399) (lf 1135024764781297750) (lf 11745419399) (lf 11745419399)) (node (lf 1712325) (lf 138551351017536) (lf 1712325) (lf 1712325)) (node (lf 1621361843598311524) (lf 882806688410271800) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1286283) (lf 3219847) (lf 90167202086948) (lf 1286283)) (node (lf 7583834159) (lf 116557896908816) (lf 7583834159) (lf 7583834159)) (node (lf 1744981) (lf 8043744303011894837332) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 1004418178912763974) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691175955) (lf 1116999920441557020) (lf 882803391284674610) (lf 3691175955)) (node (lf 12953526455) (lf 9298140883638609985564) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 122604674252808) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 118754504335448) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 1080966176089964602) (lf 945859283626115132) (lf 121506840682645)) (node (lf 516155) (lf 8855274920576303972398) (lf 516155) (lf 516155)) (node (lf 70925010313305) (lf 990882084351082532) (lf 70925010313305) (lf 70925010313305)) (node (lf 3326229) (lf 6936714443421567451156) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3277145) (lf 7305712384087305895972) (lf 11074084997)) (node (lf 1400875) (lf 1135039058432458864) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 9150566950839874437184) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 105015709433912) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301723143) (lf 878287698908119056) (lf 7748515307749944885286) (lf 5301723143)) (node (lf 1089973376418857106) (lf 8265105194513416765456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 8855446079352376918102) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 1004418179181199434) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563860617) (lf 1008900885470511148) (lf 8117414170323392626744) (lf 14563860617)) (node (lf 94905178124558541550665754) (lf 100067101294636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 891794096455729172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 14966227048) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 1116998268757762112) (lf 909834884653596740) (lf 1319063)) (node (lf 1153027620231151776) (lf 8855392014166615818286) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876647) (lf 1004410480183771174) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 6936741465019331723284) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 7969840206738331500580) (lf 13355786375)) (node (lf 3020251173) (lf 8855211853688846254096) (lf 3020251173) (lf 3020251173)) (node (lf 15101206735) (lf 119860995244116) (lf 15101206735) (lf 15101206735)) (node (lf 16040911023) (lf 105015977869372) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 963877532305375248) (lf 828755797172748330) (lf 9731956873)) (node (lf 7852204069) (lf 9150368772665060474908) (lf 7852204069) (lf 7852204069)) (node (lf 8117540287063797563540) (lf 14966128703) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643749955258445950943288) (lf 990906280049344592) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 972878685320413320) (lf 1008913530592428078) (lf 936849885348102200) (lf 972878685320413320)) (node (lf 68723839311931) (lf 9298023798844391161900) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 122605479460884) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034801) (lf 6936723444023752441864) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830173) (lf 16913031292) (lf 7969939304621831503942) (lf 6509830173)) (node (lf 15369674949) (lf 136351656640566) (lf 15369674949) (lf 15369674949)) (node (lf 1925315) (lf 882810541734133802) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 7969822183543728963604) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 909808496374530068) (lf 155655)) (node (lf 1400995) (lf 1008922877850550356) (lf 114356994801744) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 8265105217603160948794) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274535) (lf 936853737799548978) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171595) (lf 3482023) (lf 8117504231320823922724) (lf 1171595)) (node (lf 131403384971431) (lf 8264979093723850162192) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 7896161339924160348238) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 107759119622212) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 927848736091652124) (lf 6936804531906789441586) (lf 1220629)) (node (lf 100617327796375) (lf 8855364982673246896156) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 909832137216704520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 115455969452114) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 864793393975787578) (lf 7969885255928744820796) (lf 51131384569877)) (node (lf 139100906021037) (lf 8265123224305089069100) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811344028) (lf 891817740586237988) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3285391) (lf 909801898499457032) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3211601) (lf 7674593222366639472676) (lf 1335443)) (node (lf 15503515783) (lf 1080983770423492698) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 8855365002464456196160) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 936849883938816056) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187973) (lf 3441021) (lf 765703203366191142) (lf 1187973)) (node (lf 7583670289) (lf 131951059927056) (lf 7583670289) (lf 7583670289)) (node (lf 51132995625029) (lf 8855419056655101018196) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 108864469794886) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 819749701120606252) (lf 936846586007912498) (lf 1237127)) (node (lf 16711622839) (lf 9150666010240467468316) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 860278798225293332) (lf 16711950553) (lf 16711950553)) (node (lf 140754468946108) (lf 122610042962008) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 121508719730837) (lf 1135014320964337722) (lf 972880881390387260) (lf 121508719730837)) (node (lf 1564859) (lf 7896071250339426730030) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095537184) (lf 122606553202724) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490077) (lf 7748371182666264117268) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1613957) (lf 3490139) (lf 801730901410463780) (lf 1613957)) (node (lf 102816082665643) (lf 7084252365015470014480) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 9298167925027583557696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314358828) (lf 1004411581171810364) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11745239183) (lf 819744752043212816) (lf 936839989206581286) (lf 11745239183)) (node (lf 3825623061) (lf 9298140877041540218896) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632852) (lf 8855446081551400173658) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 111063493050442) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942549) (lf 1116987276527599660) (lf 7748515317645549535288) (lf 14563942549)) (node (lf 138001394393267) (lf 102266124582956) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 936830092729516052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 6051198663690790535176) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 14228676692) (lf 7969939303522319876164) (lf 1269911)) (node (lf 614467) (lf 9150666020136072118318) (lf 614467) (lf 614467)) (node (lf 942115) (lf 1004418176765280294) (lf 942115) (lf 942115)) (node (lf 3162411) (lf 7231925398996240449556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 846766897684250660) (lf 13355901063)) (node (lf 59927477723179) (lf 95667175669776) (lf 59927477723179) (lf 59927477723179)) (node (lf 132505178595473) (lf 138552693194836) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946281) (lf 1004411581708681284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14027071633) (lf 1008913528579162128) (lf 8117414162626811232298) (lf 14027071633)) (node (lf 7852236821) (lf 7084387479601361141788) (lf 7852236821) (lf 7852236821)) (node (lf 990910679573102740) (lf 860277697908342792) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140754200477880) (lf 114356189388880) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 972878681561825336) (lf 3959660571)) (node (lf 33539064438813) (lf 119858310889516) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305051) (lf 105013293514772) (lf 15101305051) (lf 15101305051)) (node (lf 8657969217) (lf 765686710691774472) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319069) (lf 963883583041880142) (lf 990900777458040902) (lf 1319069)) (node (lf 12027736550504854511682) (lf 8265105215404137693238) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8929278100447367282850) (lf 105014769811498) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 828743703081713684) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 936830094138802196) (lf 1106053)) (node (lf 11611185285) (lf 1135023662652096547) (lf 115456506429522) (lf 11611185285)) (node (lf 120410416439435) (lf 9298239979323086733370) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911015) (lf 105015306682418) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3252619) (lf 7969939285930133831716) (lf 11476787339)) (node (lf 1071961176664260774) (lf 7822284257551779889168) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 8043744299713359953998) (lf 133604958691475) (lf 133604958691475)) (node (lf 7718199347) (lf 122608700719172) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 963877533110681628) (lf 828760194950823986) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 9150539909450900865052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 1004423672310235144) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 115456506323026) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958042) (lf 927848738104918074) (lf 7969903270327254335548) (lf 10478164998020239958042)) (node (lf 139101174472861) (lf 8855446056262632734764) (lf 139101174472861) (lf 139101174472861)) (node (lf 778327) (lf 936853736860024868) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 936823497069035528) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 6936741473815424745508) (lf 1409359877)) (node (lf 11208532105) (lf 1080987066810892384) (lf 11208532105) (lf 11208532105)) (node (lf 44535523106831) (lf 8265096213702441074752) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 1004421476508172344) (lf 16040943787) (lf 16040943787))) (node (node (lf 11611119749) (lf 3383707) (lf 7969822193439333613606) (lf 11611119749)) (node (lf 3959873587) (lf 8855364976076177129488) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 9298167936022699835476) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 122608834936902) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 864785697394393132) (lf 990889782341763122) (lf 14429642899)) (node (lf 16711688377) (lf 6862972516317008347180) (lf 16711688377) (lf 16711688377)) (node (lf 67626206978123) (lf 1004400583371014164) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007735) (lf 122610311331932) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 13087801408) (lf 103361341620284) (lf 270359)) (node (lf 4362575929) (lf 116559910174766) (lf 4362575929) (lf 4362575929)) (node (lf 123709622460577) (lf 105014367256612) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490079) (lf 738671709997269012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3244381) (lf 828752498369429540) (lf 1105927)) (node (lf 102816082649227) (lf 9297861653864642740240) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 116562057658446) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 972882535489667132) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 990883185271996454) (lf 11745222791)) (node (lf 7852236851) (lf 9298239956233342550032) (lf 7852236851) (lf 7852236851)) (node (lf 121510330785989) (lf 9298239996915272777818) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926621122665) (lf 111057922941002) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416458889) (lf 878301994572759086) (lf 7674737348549831868472) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 9297996777246626889772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 1004418175557320724) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 666607518889443336) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 14631329882) (lf 972885279436898372) (lf 1237135)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 122606687453222) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 801722104512135188) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188959098322862084) (lf 3211625) (lf 8117450188125295378468) (lf 1188959098322862084)) (node (lf 59927477723173) (lf 9150368766067990708240) (lf 59927477723173) (lf 59927477723173)) (node (lf 132506252353681) (lf 136353804124246) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084186217) (lf 936856487451033668) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570207763) (lf 1116999919636250640) (lf 882798992701292586) (lf 5570207763)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 860280996443275272) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200232120) (lf 122609506025552) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 6107389979) (lf 927841589735833654) (lf 990893080876646456) (lf 6107389979)) (node (lf 4362575901) (lf 138550008840236) (lf 4362575901) (lf 4362575901)) (node (lf 121510733455517) (lf 1004393987374891044) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050849) (lf 7969822176946659196936) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319057) (lf 1008919579315667022) (lf 8117513259410799607882) (lf 1319057)) (node (lf 127008023109831) (lf 7896071256936496496698) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 93465736896554) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 7969840197942238478356) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 972858890620960788) (lf 1597573)) (node (lf 1368103) (lf 1008923977362178134) (lf 120954064535644) (lf 1368103)) (node (lf 1712331) (lf 119859653066816) (lf 1712331) (lf 1712331)) (node (lf 1108016365720617126) (lf 97864320278578) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10537279627) (lf 3449251) (lf 972867686713983012) (lf 10537279627)) (node (lf 4362461229) (lf 8855301925681393827856) (lf 4362461229) (lf 4362461229)) (node (lf 8043744303020015894674) (lf 9298140911126400680014) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 909835989198389318) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295474325) (lf 1080953531236483100) (lf 846774593728774194) (lf 14295474325)) (node (lf 4362543159) (lf 9150548916650155622428) (lf 4362543159) (lf 4362543159)) (node (lf 1549304248486510676) (lf 105012488142856) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329235005) (lf 118760074444888) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 963877535123947578) (lf 936852083566051388) (lf 121506572230805)) (node (lf 1135012671898730652) (lf 9298239971626505338924) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827031) (lf 972882533879054372) (lf 1827031) (lf 1827031)) (node (lf 3457297) (lf 74774039298056) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 765702103854563364) (lf 4630683653)) (node (lf 12349391012) (lf 1135030264486920288) (lf 12349391012) (lf 12349391012)) (node (lf 100949364644900102929432590) (lf 8043744292016778559552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930667) (lf 122607895380024) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3539327) (lf 8117414160427787976742) (lf 1171471)) (node (lf 133603213598867) (lf 8855391997673941401616) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076821) (lf 8265123247394833252438) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798647) (lf 936859785985917002) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659209) (lf 13087637548) (lf 7231970454783723536440) (lf 10134659209)) (node (lf 32439015923739) (lf 8855220876281263800364) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 1004406080929234964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 7248609375) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 1008911876090257472) (lf 8117459212916736180292) (lf 188431)) (node (lf 141300197728417) (lf 131953073193006) (lf 141300197728417) (lf 141300197728417)) (node (lf 9445746397716005126304) (lf 1004400584578973734) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227941) (lf 7231871355800711905300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 7305757420083579682852) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 94567664025616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 131955220676686) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 122608163815484) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 927848735286345744) (lf 801734199945347114) (lf 1187857)) (node (lf 4094107685) (lf 9150359765465805717532) (lf 4094107685) (lf 4094107685)) (node (lf 121510599237781) (lf 9298276037806919712880) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528305946681) (lf 1004418179583852624) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 972865490509791368) (lf 927848737299611694) (lf 7748569360841078079544) (lf 972865490509791368)) (node (lf 1548349) (lf 7896071249239915102252) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 990873288258060308) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 7969732104954111623176) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826959) (lf 16107462768) (lf 909835983359918150) (lf 1826959)) (node (lf 1459212463387459588) (lf 9150449851752004452406) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1990887) (lf 860288695306485802) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 7305739396888977145876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9731907719) (lf 3342697) (lf 8117459195324550135844) (lf 9731907719)) (node (lf 12684992677) (lf 7896026197850478526480) (lf 12684992677) (lf 12684992677)) (node (lf 63228026216531) (lf 136354072559706) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584194641) (lf 945863680263340100) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 878296495806578716) (lf 936842188229836842) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 9298023790048298139676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 1004403881100640264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 122609506091088) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 7453367414664683094076) (lf 14698127515)) (node (lf 68723839311901) (lf 8043735273822407524396) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 1004400584444756004) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249018049) (lf 7674692286165279014920) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813457) (lf 1117005970372755534) (lf 111058459918410) (lf 15100813457)) (node (lf 1035945575395639430) (lf 116560715481146) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 860288695843356722) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 846758101591228436) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 891794097328144404) (lf 286725)) (node (lf 417827) (lf 981901277938794580) (lf 990906274479308880) (lf 417827)) (node (lf 12175256455500754599946) (lf 8855364999165921312826) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15369535652) (lf 891817741525762098) (lf 15369535652) (lf 15369535652))) (node (node (lf 1187977) (lf 3309933) (lf 8117477209723059650596) (lf 1187977)) (node (lf 3154436111) (lf 102264245534736) (lf 3154436111) (lf 3154436111)) (node (lf 102158438020455122562727954) (lf 136355548954736) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541456) (lf 990899676537126980) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 990885384295252010) (lf 14161240211)) (node (lf 101717107957927) (lf 131951865233436) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1004410478170505224) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 1004423677276291154) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 1116999922186387510) (lf 882808888305942588) (lf 14698373275)) (node (lf 106115557187757) (lf 8265105209906579554348) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832803997) (lf 882810541331480612) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 846751504521461768) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3457359) (lf 81371645968404) (lf 1204363)) (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 1810641) (lf 7822347334334842257472) (lf 1810641) (lf 1810641)) (node (lf 1621361844068098148) (lf 1004410481391730744) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1417355) (lf 3375485) (lf 90167738957860) (lf 1417355)) (node (lf 7583686673) (lf 117657408552976) (lf 7583686673) (lf 7583686673)) (node (lf 48933972369477) (lf 8265105231896812109908) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131123) (lf 1004421477447696454) (lf 8121131123) (lf 8121131123))) (node (node (lf 3691175943) (lf 1134996726765027356) (lf 891810590539431986) (lf 3691175943)) (node (lf 12953526455) (lf 8855446047466539712540) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930389) (lf 860277698713649172) (lf 136904298930389) (lf 136904298930389)) (node (lf 114852675792889672121417788) (lf 122610042896472) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12684894365) (lf 1080971125435793466) (lf 8117540273311982485564) (lf 12684894365)) (node (lf 516151) (lf 105564793733166) (lf 516151) (lf 516151)) (node (lf 53332555800609) (lf 1004423674189283364) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375389) (lf 7231862348601457147924) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3342681) (lf 7674647265562168016932) (lf 13221568645)) (node (lf 32438747504683) (lf 1135039060579942512) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717255) (lf 9298140903429819285568) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144620) (lf 122607895478328) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301985295) (lf 774708755769425936) (lf 882796793678037030) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 9150548910053085855760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 9150593984532266614870) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 972888576562495562) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139159) (lf 1008913530458210348) (lf 846777891995222072) (lf 14564139159)) (node (lf 94905178124558541550600218) (lf 7822239236948668891180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 1004411578487455764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 12818743404) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 1135012670153392192) (lf 936856481612562500) (lf 1319055)) (node (lf 1153027620231119008) (lf 8855419035764380090414) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942183) (lf 1004411579695415334) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 765693308298412052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 8117414159328276348964) (lf 11208351879)) (node (lf 4094009387) (lf 9150359758868735950864) (lf 4094009387) (lf 4094009387)) (node (lf 16174948559) (lf 123159530176596) (lf 16174948559) (lf 16174948559)) (node (lf 16040714415) (lf 122608163913788) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940559) (lf 981874338628845584) (lf 7231970447087142141994) (lf 14026940559)) (node (lf 7852204053) (lf 9297942725255005323292) (lf 7852204053) (lf 7852204053)) (node (lf 990910679573217428) (lf 860268901815189512) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 113643749955258445950812216) (lf 990906273606893648) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 1080971124630487086) (lf 7969939296925250109496) (lf 1269787)) (node (lf 4094124077) (lf 113261241024556) (lf 4094124077) (lf 4094124077)) (node (lf 12839366271999406669852) (lf 105013293449236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658034785) (lf 747672312182259720) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346513) (lf 954876381639639118) (lf 8117513257211776352326) (lf 4362346513)) (node (lf 15369543813) (lf 138550679928886) (lf 15369543813) (lf 15369543813)) (node (lf 1925283) (lf 891817740988891178) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 8117396136133673811988) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 7969930269934786052116) (lf 155659)) (node (lf 1466531) (lf 1080980469741125716) (lf 8117540285406610391122) (lf 1466531)) (node (lf 14698537163) (lf 8855446063959214129210) (lf 14698537163) (lf 14698537163)) (node (lf 7986798663) (lf 1004417078058942514) (lf 7986798663) (lf 7986798663))) (node (node (lf 1269899) (lf 3424627) (lf 936838889426518052) (lf 1269899)) (node (lf 131403384971407) (lf 8855274904083629555728) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 8043735292514105196622) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 122608700686404) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946329107) (lf 954852741669879836) (lf 7305739413381651562546) (lf 1946329107)) (node (lf 135801968418983) (lf 9150512887853136592924) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 1004418174752014344) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 122609640243282) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478020867438799962132) (lf 12483584058) (lf 891816087292264508) (lf 10478020867438799962132)) (node (lf 139100906021021) (lf 8855419034664868462636) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 1004411579561197604) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 909801898767892488) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3244369) (lf 7969741127546529169444) (lf 1597587)) (node (lf 100617059360903) (lf 1117012567442522202) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 9150512907644345892928) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742763) (lf 1004417078461595704) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611119761) (lf 3506557) (lf 6936777503711955402790) (lf 11611119761)) (node (lf 7583834129) (lf 136349106503696) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045651) (lf 9150566961834990714964) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389599349) (lf 122608834904134) (lf 8389599349) (lf 8389599349))) (node (node (lf 1499287) (lf 878301994438541356) (lf 936846586276347954) (lf 1499287)) (node (lf 16711622839) (lf 9298239962830412316700) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570708) (lf 1004393986301149204) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1153060609606779068) (lf 120953259155548) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14832607389) (lf 12885426211) (lf 990895279094595644) (lf 14832607389)) (node (lf 1564855) (lf 8855301942174068244526) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095471648) (lf 105014367191076) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522845) (lf 7969732111551181389844) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 6936804524210208047140) (lf 11074183301)) (node (lf 96218878664843) (lf 85771570872336) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 9150666030031676768320) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1004413780195098684) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 936839989743452198) (lf 13892722831)) (node (lf 7852204083) (lf 9150593946049359642640) (lf 7852204083) (lf 7852204083)) (node (lf 121510599237843) (lf 9150593986731289870426) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781943) (lf 111057654505546) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416360585) (lf 1116999921515298860) (lf 7969876246530466807864) (lf 12416360585)) (node (lf 103916399583387) (lf 7822257251347178405932) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 1004417076045676564) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 6567707497755597504520) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 14362001443) (lf 8117513256112264724548) (lf 1269903)) (node (lf 680003) (lf 9298239972726016966702) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1004421475300212774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195179) (lf 7305712375291212873748) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 7305793448880598712356) (lf 13356032135)) (node (lf 4094009381) (lf 7822203192758487072784) (lf 4094009381) (lf 4094009381)) (node (lf 16175079633) (lf 119861129461846) (lf 16175079633) (lf 16175079633)) (node (lf 7584211053) (lf 909834889686761540) (lf 7584211053) (lf 7584211053))) (node (node (lf 936836693155233928) (lf 1080953530431176720) (lf 846770195413827626) (lf 936836693155233928)) (node (lf 7852040213) (lf 102265050841116) (lf 7852040213) (lf 7852040213)) (node (lf 1761367) (lf 738665112055087112) (lf 1761367) (lf 1761367)) (node (lf 1153058410315055288) (lf 122609505992784) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 972878681830260792) (lf 6107144219)) (node (lf 68723570860077) (lf 123156845821996) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 81371645861908) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657838145) (lf 801715507710803976) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805813393) (lf 981897979403911246) (lf 108859436662854) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 8855446061760190873654) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 93465468461098) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7231970434992514236436) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 7969939277134040809492) (lf 1138821)) (node (lf 15369347237) (lf 1135023665269669972) (lf 990910672525819992) (lf 15369347237)) (node (lf 8634058124478159274122) (lf 113262583201856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 122607492726834) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3375481) (lf 8117513238520078680100) (lf 11476885643)) (node (lf 1071961176664260750) (lf 7896071233846752313360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 8265105228598277226574) (lf 133605361377491) (lf 133605361377491)) (node (lf 111830139851395719213236274) (lf 107764958265412) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537312403) (lf 981874339434151964) (lf 828760195756130354) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 9298113862040845713436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 105012488110088) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727732084797) (lf 122609640308818) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10478164998020239958036) (lf 954865386523361338) (lf 909830486607085628) (lf 10478164998020239958036)) (node (lf 139100905906333) (lf 9150593961442522431532) (lf 139100905906333) (lf 139100905906333)) (node (lf 778319) (lf 936838888822538276) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 945830696323792904) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3227987) (lf 7674611236765148987428) (lf 2483101701)) (node (lf 12416508041) (lf 1080987068958376032) (lf 12416508041) (lf 12416508041)) (node (lf 61028197556295) (lf 8855392024062220468288) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 990893079467360312) (lf 16846250155) (lf 16846250155))) (node (node (lf 1286277) (lf 3408255) (lf 7231970444888118886438) (lf 1286277)) (node (lf 102816619585683) (lf 9150512881256066826256) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 9150666041026793046100) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 108864469893190) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 878307491996762156) (lf 97863783481394) (lf 12282159239)) (node (lf 2039993) (lf 7084333445201925619756) (lf 2039993) (lf 2039993)) (node (lf 51133398212635) (lf 828743701672427540) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007727) (lf 120954064437311) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 954870336271843392) (lf 103361878491196) (lf 221207)) (node (lf 96718788228421268288241696) (lf 117659421818926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005191888) (lf 90167738884132) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522847) (lf 738671710534139924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 828752498637864996) (lf 2617319431)) (node (lf 129205167022219) (lf 6420241635954756255760) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192783) (lf 117661569302606) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 1004421476776607804) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 10939924496) (lf 91266713714726) (lf 13892706439)) (node (lf 3422855189) (lf 7084324429206577840156) (lf 3422855189) (lf 3422855189)) (node (lf 121510330785941) (lf 9298276025712291807322) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621122649) (lf 122609103372362) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14564139169) (lf 878304193596047406) (lf 7969885253729721565240) (lf 14564139169)) (node (lf 9224227824150620029082) (lf 105564659515436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 972882532805312532) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 666607519426314248) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 15033172003) (lf 990899677946413124) (lf 1564823)) (node (lf 1728707) (lf 7896071254737473241142) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 105014501474342) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 801722105317441556) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188959098322862084) (lf 3228009) (lf 882795693897973796) (lf 1188959098322862084)) (node (lf 103915460059301) (lf 9297942718657935556624) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080987069898670224) (lf 138552827412566) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695761) (lf 936856481008582724) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570224147) (lf 1134996725959720976) (lf 891806191687614506) (lf 5570224147)) (node (lf 31339772796967) (lf 105563585773596) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 860285394489851912) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 114356994572351) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 927848737836482614) (lf 101162318364728) (lf 10537361555)) (node (lf 8389140541) (lf 8855364991469339918380) (lf 8389140541) (lf 8389140541)) (node (lf 16980353243) (lf 860280998322323492) (lf 16980353243) (lf 16980353243)) (node (lf 17249050817) (lf 828737105206640648) (lf 17249050817) (lf 17249050817))) (node (node (lf 1581217) (lf 1080977167783411747) (lf 945866980207509578) (lf 1581217)) (node (lf 1035945575865442498) (lf 8265006138411358617658) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047258149) (lf 122606955888682) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 8117414150532183326740) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 972858891157831700) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1080981569252753494) (lf 120954064568412) (lf 10847144907794593103878)) (node (lf 14832722117) (lf 123158187999296) (lf 14832722117) (lf 14832722117)) (node (lf 13282196226605860044900) (lf 122607492825138) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11611021451) (lf 3506553) (lf 972867687250853924) (lf 11611021451)) (node (lf 3154485265) (lf 9150449830861283524624) (lf 3154485265) (lf 3154485265)) (node (lf 8929188018558074372242) (lf 9150593980134220103758) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 909835982755938374) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 1080971123422527516) (lf 846774594265645106) (lf 14295408773)) (node (lf 8120639543) (lf 8265123215508996046876) (lf 8120639543) (lf 8120639543)) (node (lf 136903762043093) (lf 74774039224328) (lf 136903762043093) (lf 136903762043093)) (node (lf 68726792364093) (lf 118754235899992) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684861595) (lf 981886984287633466) (lf 936852083834486844) (lf 12684861595)) (node (lf 1135011022429847708) (lf 9298276000423524368428) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827023) (lf 972867685841567780) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 74774576201736) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 6789203550022498926628) (lf 4630814725)) (node (lf 11141415048) (lf 1117024657037197347) (lf 11141415048) (lf 11141415048)) (node (lf 100949364644899552838074382) (lf 8265105220901695832128) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930661) (lf 105015709368376) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154255887) (lf 117658683621443) (lf 846767996390572070) (lf 3154255887)) (node (lf 837769598262853778) (lf 9150539902853831098384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327403610181) (lf 8855419057754612645974) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 936859779543466058) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376981) (lf 954870334929666092) (lf 7305757431078695960632) (lf 12416376981)) (node (lf 67623924949035) (lf 9150368781461153497132) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 882810540257738772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 14966161512) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 1080969474624847936) (lf 891820486144081988) (lf 778263)) (node (lf 869299194305118368) (lf 136351119769646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9445746397715736690848) (lf 1004403883113906214) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3260709) (lf 7748380189865518874644) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 7453331372673524531236) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 7600833256674315042832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513271053890756686) (lf 136353267253326) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040943823) (lf 105015977803836) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957257) (lf 954852740864573456) (lf 6936804527508742930474) (lf 5435957257)) (node (lf 4094107669) (lf 9297933718055750565916) (lf 4094107669) (lf 4094107669)) (node (lf 119311307415701) (lf 122606552866852) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926621024345) (lf 972891881539829840) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 972878685320429716) (lf 954870335063883822) (lf 7969930289725995352120) (lf 972878685320429716)) (node (lf 4362575931) (lf 8043645201829859950636) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767837) (lf 1004423673115541524) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067569) (lf 8117306057544056471560) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 16107724912) (lf 909835983628353606) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 116560447045686) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892547) (lf 1004403883382341674) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 7453313349478921994260) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9731907719) (lf 3178861) (lf 891802893421166628) (lf 9731907719)) (node (lf 103365704237220) (lf 8264961079325340647440) (lf 103365704237220) (lf 103365704237220)) (node (lf 50033618214931) (lf 138553095848026) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584161873) (lf 1004418178778546244) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 936842188766707754) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 113260167282716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 860290892048072712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 972892981051457618) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 7674728343549600366652) (lf 12550627475)) (node (lf 4094009373) (lf 8265096202707324796972) (lf 4094009373) (lf 4094009373)) (node (lf 123709890928797) (lf 860288694903832612) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248952545) (lf 7969840191345168711688) (lf 17248952545) (lf 17248952545))) (node (node (lf 15101075617) (lf 1135020366734786638) (lf 945870278742392912) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 123157785346106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 1004403883919212594) (lf 7852564549) (lf 7852564549)) (node (lf 3506497) (lf 7748515297854340235284) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p30710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109c145828d089e0fea37ac6790c851bc637a873f0de149b601c80372532453a2e6c5cd079249b22e6c5cd24db10848a74811a53e1ef22e6c09301ca3dd48b885ef0bae174c2e68805100e20243c387890f16204443a8883084645ac94284172522457c8b787190cee49b43215285884645c494283d9252e13b48b5917122de1c6420e915f0cee31b4634877325371c2439552978a6245c494280930b9a201c3c48795100a1e1c41a83d90c0e4a5c078924f0202121c8b3529781ca3dd42ec85d7009e00c4945c05500f14a1626584c509663f948b5916702024a2a2e6c5ef07bd0396072929701ca17348a7928522dd4a063c588830c8d206693288048b9b039404890e122e217bc94088050f0e1f348b888190d22444c2e685cb01ca0224013916f04d217642ea824b06720b12945c5d70baa1294259928a903320648b7528784ca48b240cc0e522e217bc94d90530c0a453c94088050f0e206494b5281811e4a0240cc62d01ca4a6c8298605229e0f24044801f0bde20644348409085a4aa48ab860b0b9e081494352a98bae17441fd52a7840a081c870928d22254a6e07282110c0e4a1494d52a590fe228c43452858c5a4a1294dc0e5252f024c8ac526b879a18b42e7524f8d1e1a448b3810922251f1e38c842922d51f1633b82138c5a191a072c0e520a645c4109804305de3f92109c0e520a6084c8b885d90bae00c417782d90f8a3f92072c21322e217642eb804522de00c4072867904c618148a7916f0bde09f413c914321c21c6c317864511061e2c40483c924f63f9416a87c581fe444a3d1c3fd22ad0ac60fb815e81cb45bc07291430f4619e48b791710e360ac42e147a3a28609cc8b742b18bde0ac4440478d90161e343d1811481cb38d47198045042617642eb803101ca3f94302914f079245bc8b885ef24f6201c33c82b18f1221d411a86230c1a42d2072d29b035203ec07280ba842745bc15891430bb2174c7198e350426438413d92a504bd084e1098063216a45bc101806522ae182c02a82830f8e49aa158c5ef22e2015403190b500ca455c305802104260ac4870826d0c5e1c6c3e28787249d1f16136862f0006080c2ec85d50f8a1f34110824b05aa0bd419c82c722250ac68b882b105d6414a158c21300c2017c00a91710bb2174c7198e350c0a453c8b7803d1fca09e412e828105624a4e05d81990342077a109c06100be00548b885d90ba638cc71a92970426414c8b7929321c209e412e825f05024a948a192a703be05ec32682b181ba0ac2953c01501d202ec0d082ed1fc94a96030805f002a4a6c1a781dea5274a5c03190b50426414c8b7806522ae182c02a91710bde4a4c131862f040609f48a1871b0cf20a0c322821f253b492443f5293a52e018c85a9293229e45bc317806522ae0f2c8b885ef253a450c136871b25470f7c32592a190124a7e44a8882a53b018402f8021002a17642eb8e331c6a4a6c0ef819f00fe02ea94dc1a701d202ea109c063216a080c01091710bde17642ea821305d60b648a19113058a0d2413290e0a527080c8b885ef0bb2174c302905322de084c131826b04ea0b6494990e0a53318148295297a2de17bc3dd878910ea01948ab860b252b19e4311529384be450c1a49112a52310b422091570c1601641f8528f8da204ec18a528d8bb217541a482c4a4ff023c93f528ba2ce150425052899032228c4025285a2de1814829928922da17bc2e88089079a10948af8677250a191c9258408a51309ac943c09121c14a16015801f085a10bc1fd9156a50719e43235281879249ec7f28e331c6a0f7c01c8f7524ff023493ec149027a077a93dc5ff007a132c1f152798d3e1c4c162527783ca07042d687b1116a216a93ac65b0d0d49ce0e381c505321d3c18b52718cba0a62326c091017519262cc85be8b8719342e18648a4df052c345c13f03bd1a1634287410d151f6e316864a8fb3452411990c0856319e42f882730e360ac43ec87db0f121e2c44088770c8a49b62e2862281f703f407d81dea4d709a492e5261a4c21f12928c667089d0a5e1d882968e67167c33384528e631cc439e8732801300240019250a4d3167c227481790b2205a933c8a3103149963c38810a4c7001c000860d043d49864518872a4bf228c3e648139026206a92ec007000618bc124525b8262077a41cc78d10714966004800124af182c1f852558f1221d2409c7891025494e3029244a4a318b4204524f90fe192a926c78f0fa5492e40c88a310fd1f1e3e3821e904318148ec429387620a4a3c7c78f10411f1e3e388a50f9d492645187c4a48f0f441f447d1912a1f42922c2090435490e08084d302411e76446879ca48304d409c8030826704dc0998030a47f04b40958030878b0eac1e2523d8b36119c207844ea4770e240f883c4a4731fb445a88a6810703fc161407f80fe020c01852378e8a1d041278296a46b07b40978162a46717cc36d86b4a45b080410948f18416177415c823085930b2491688f120da0b2c88f522f8e8a1cf41298358859348bc17082c905ba4132918c7450e7a05ec1ab48f1859e0b9482048cb9196259c15188f0a45b48b4917d22f05aa0bac81f522fa0b20b4488b522da09e443416c914aa45719f433f91b491970a9415788caa4531d143a1922780ce01ac0ef522580920482911c1eb076d) (ReplayFast.packedGroup 6 0x101a205c3cd081510161e68404890f0f3c24345ad8b2216b22d4c5910b5116ae2c885aaa18b07ac8625071875a41c21f4c3d107d14bce1d592f2878f07fc1e352d18b3a4b427d8c3ad1f614bee1eb92fa8437082410d52b983d24ae2125c63104954ab635092aca4f70f2493d457f83e615fa954c065255149e610792788f8f0e943e3478787961e1a441c59b110549c61d89270852b0ec414a429b87620a6a229c59f08a50966106825884bb083412e425b841a096a2a2c59b0a89105e1ea84168107083c041444d8b3e1132225c59f089511462cf845086270ebc1894317875e0c5a18cc3af0631126e1eb849a86b70eb41ad4355875a0d521a9c3ad06a508c6105823084bf083412f42bf841e0afa161c20f0585128e1eb84a2893b0f5c24e43fd87a60ff2286c59d0a19142e2ce850a8a1316742844311875e0c4218ac3af062948de0689236a4770eb491d42c7841e0b1a160c20f05810b1610782c484c3083413043fb87a60fea1fbc3d307ed0fe61e983f889430f5c25045058b3a1412283c59d0a0d0f061d583c087870eac1e143bf87560efa2ddc5990b7548f632d923c8a9b166c2a645498b3615222a3c59b0a8d152e2cd854a8b7316642dc45b78b3216da2dec5990b790ffe1e983fea45f0cbc917461987ae1862973c20d25cd4afe0f892be8f2b083c3ca528f875e4a3a995c03d07c14ca63f4884190ca21023f3c89d0fcd4c9e32e8682a19307d40774893901a224a7decfbd21914c960f883c4a64707dc1e242918eb20a440ef43ff80de186c1ff532181aa034401843e187920f82917c3af0d8e04bc18a50c58b221dbc2d64fff830648ba7dfcfbf0952130c25f8ffe9f7f3efc25b84b320013efe80b84cb2399127e1eb849e9f7b3ef47df84cb21893ef625b84b31f794c7e1d880cd24e14c763b38595263211ec424884b116a22ac42d883d258e06d427e531b83ca219c0c987af90061eba98cc1750e0611ec29e531783ea056a838c70b06a93eb67d690711f4e12c483a45b18b2216c21f4c04707d14c562ce85990a5d4c4e32c86570bd94c461d7812f06214c3e42f889b913a226a986c59103ca157c2d644aba00a475425591d0a61740848eb84b524254c2639f87470e55127e350849ea60f0f5c1e884e8a1a31dcc39650c99f82434425a90c8a60b35c478b84b51d354c0e7fe91a5096a462224fc109093d0d5e1d68356a603070c0e6815a8fab1fdc3ea52ff839607640ad52fda5ee07b40e681b0a5f7040425046198b36167424d46158c3218543ac52f9849a0d5297bc1ed02b54bd61538bb0a12f0f5c080849e9f631c2c1ab4fada12e3eb42568fb0a12f131c25a909684db18bc102826d0f151e8e3b987a2a5e71ddc1e152f187ae127a977c60b00b2189403c885990f61e5e42c8796a5db07d40b152eb825e0c5a8dfd1bf238a10bc8e54359875a0d62974c3ad0e160d62973c6390136097a972c75d0d5e1c9214cc3b105314b8e1d581f1077d4b862fa8624a5bf0a5496ec6650cc217b296dc4f10a390f761e483dc878f1e0c1e352d98bea0f8296bc20904660c5411852d5977e308c1518aaea5a71d7c39252d182621422967c1c3039a0572125c2050116092a966c20904fa086a1f1c5fb07c5203642c880ca597070c0e681628437012c10d47a58fee1e92964c11303254b1e28b85aca58b0eac3c181ff07854b0e3bb872ea5831e0c0ff83c4a57f0e5495ec77707894aee3b183b6a57316443b5845d0b5d4ade0fd83c4a56b0f242fd83dea5671c143b88758a5630f4c2cf859d07fd4abe0fe925082cb1e0c0b245bf811609220b2c59903fe16fa0b0c161038a0592956c10909450c061d38300a55700e41ef92a780ea17362e68806a54b00e41ef42bb806204cc15d8314a53300c40bb81de8faf22d43eb41918b2216bc0c8929790ba4a4645587a8a50b07dc936c13102c51c1638387050bd949ae0fd9251819a03ba927c3ab078d45ae0b7853ea2cf167c06c925091071c34248854890eb1ffc431c86510c51f3602480fb00611f1e381817506891e8e32b87588aff16642bf85ba8f2b1a8408482c28f17173c952864a8f0f184402e83f28c8b01dc3dd85cd914a1e52227c65d0d0d03968b680e51eea113c829926d0b9a45642f7916f0c5a09c491687bd0f16220c3c386790c891e2602c80788f0f1e1c8b787c722e11e1e22786068deb201c02c87890f2a01e2352c2a70c45113e0728f750c0a453c93685cd22b20f342f7916f07be20243c588830c5a1bd40728f750c0a453c93685cd22b20f342f7916f07be201c3c48875100a1e1c43491710e36450c35290b5089e008403792a722ae182c355926a889f17bc0728f7524da17348ac916f0c0a453c1e683df100e1e2443a844f0bae174433c86230c161e8a352c2030c1a49ac3528624889f03947ba8605229e49b42e69159079a17bc8b783df100a1e1c41a87cd0c5a45c42ec85d509de113c8b382c5067245ac38d9143251a438404592a704d2092a8b5c0e51eea49b42e69159079a18148a785ef22de0f7c404878b110618b437a516781e2493c084916709661212227c0e51eea18148a7926d0b9a45641e685ef22de0f7c404878b110620143c388690c5a45c42ec85d70ba238cc71a9113251e081c348926b0c1618348ab90b500de08c433c86430c8e1c64134916b21c2)) (q (ReplayFast.packedGroup 6 0xad435e83430b9e1f449e8834482e71adc57289231242493c9e98741068a0d0c9ec817304922bac3e886bd0b9d06e622a87610b4207942b093a10f52217444881b915a62a7c54893e314ce190439387290dfa1acc5658abf0ae227169a68476837311540f293a110ba4a443b085610f5216840dc8c4f18264f8c5cd829f032e06545e6811302de32dc66993df02d106e60f2856108aa4e8442e929103721d843d482a7055a19bc9ee8bfb16c62ec412682fd187202ae0558bdd13830cac0b542fd8226065a0b5c223052a0a4c3a782fc815727044e287610ac21ea45fd81e527422174448810f252202ac430879d10be1f9c42d859105ea0e9c9b5931d25a6488c436863d0d7a065c0ca80e302d61eda9b5c6f70dfa31140c3857126d60d6a9eed3dd27cb4f8c1568b72a7c70e1c9f0c331077d19be39b866f26394f7e9ea8476837306e40ca53d58ae21d0439e80d9081e0a642298545044e08949ea53dd8ac211543b093db8f52300a9ecc22305320bf60ea831682d7044417382db036e05ac009805705f94f5e30d806f07f94f5624583fca7a70acc15a8aeb04460c4a9e8c17304914f3e579939b870e4e6a99cc24d0d57036499c410f8d561be496940ab821e02aa9e6d255100d4f2e22a8684a793010c0308030a78f4c642d653c5839e03ba9a8c70926a14f0e12e82590c724d9a9e0c84b10b94efe3d687fea77b4dfc1f053238f024c8a9ddc74926dd4ee615b8030a56f1e0495b53b7849a4ba29cac16d272905de0bb817900614e561b89394a57b07ec95e430d861a0b0a9dac7730d054ece3648758a763195421d469b8d361d629d7c1f1275b1e041e253ab809e49129d4d2550f754e9e3ff88630b614e660bd9398a74b09349b781cf25d14e8e0b6836303294e862b087610b5d4e7e3c09326a73b1ddc991539ba646093439e874106b2073c9b75399849a4dbc9cbc74906b14e5637f8346a4b7167492d41f38efe07ca9c9c8910ff54e4608d811700614e3e1238346a47b48f420780d701a6151c2498030a71b20a4438538b8a4649b29a4c0bd03724d229c4c17d26a14e1e39e87410a961524973849326420a5a98ec76b263a4ae29c2d25511014cf63ba858126794e0e2398684a7030a4c14c866104bd4dfe3e1880ea6fb07540ad537b83f216ea9bcc133062d4dde3c08168a6cb1c4c2a6416983ee4d92055c1690325027e055809f00614db69b6850ca6eb04bc18a537388de1a129b8c78303fe4d92387c01905850af6387817f057a0d6a9b7c24d052d4db63ca835aa6d71e542a4536990921e9a9b3c1870a954d96198924ea6c71c9c458c7af11614d8615b8310a6bf071c0ea815ca6bb193c343535ba63a16ba9acc1f90b794bae2c085bc83e707cc975535782fa152a9aac651087514fe37e853ea6a71fdc4575351881e152a9a2c1e526894d3e2079166a69b103c9a5c1870e26152a9a4c347048a0a5a9a3c0cd052d4d1695c9343a52e06529a0c0cd26754cfe43a85aea67b07f423885bc8a7b05bc37e847b0a794cee32e8296a673199c14b53378a5216ea99ac83910154cce1c382c4a6631bf429e532f9122223a996c1d502c54c7639393199122217297cc3ab078d4bae2c185bca5bf20343da47d58faa1eda96cc11902bd4b1e436885aa5771e4442d406180be01840ef52ab83ee493a952c1c110e14a8e0528030a5271d842b085aca50f197414a52778fea219a939c1090d420b1292bc01500420482911c7250bf21c9a148c3b1052145ae024929285770ebc15d48bd8b2249da45dc3c9254522e635c931c916f0ebc97548b587624b7a0c8c1e5032122ce1e492aa89573efc25548ab8ece4b1a454c59326311e8e01c92d88e0f1c1c3d148a587624be2451c3a325750f8e1e483e2913b0f2495245bf8c6216fa44ac59322d522360e4927290cb0f2c92b484d8bee4a1a124c205049110361e6840c8b5f16442d743ed87960fb21f9c3cb07e50c0e1d383028443080c110421f8406087a204c3cd08110c161d3830485ff0e9c17f42fd874e0bf21a1c3a506850a261d4828890070e8c91143b787460eda1efc3c907bd0f6e1e483da890b0f3c24243ef87960fba1f8c3cb07e112061e7848089130f3c2444483879e120a29fc5930a7d10ee2cb843a8f67200c3d94801900620023fac8030fe91fae40187ea838321940e047ad90ca1eb2414c86510511fde432884c80271fdc00947c38fee1f0a3ccc7f70f31209e44688268d2f227434b483b913a20ea3f0c89d0fc120fe44e883e912322ac454484b9156212a3f7c8ab0fdd1f7e45587de90db22d44364791916a1e42424c8b51091209645a88248fdb22d43f647e3916a1f8a445c88b1121215e4458856908b222c4224855912a2152417c895105d207644a881c90872294421482d914a20b2434c8a310d11e164518784906b228c41a473b917a1cea447c8b70e7521c645d873a90df22e439d486d91661cea34bc88f0d2d173e43685ce90d721ac2e7486990d2173a3dbc8710b9d1ed643785ce83831ed40e047b38f6e07023d8c7b303811e463d881c080271e4400947858f0a004a3d4c1e50b2216bc42e88ab0f5205b40c988a90dfe1c9442d88b50fda0b6c1a24341874a0d021a2c3a506890d1e1d283468a7b164c29e44fd8b2a13f227fc59509fd10fe2cb843e887b165c21e4407879a) (ReplayFast.packedGroup 6 0xe141b88b50a79f15840ca53c38fce1fc29dbc7ef111d4e3630183e0a7134c6439453878efa493a1ddc37107751f36048820d0f994dae2ad855919694b6696c8c86a6c7115c583535b83ca05bc2aa9343a68616b29a9d35322ee1b7491053538db21b848bd534f8d724cdc44f8863108216c40da84fca69b190439453498276143299bc6b90dcd4c761d6817b03bd4bd60bd8358a5cf1cf434348f1823a0572186c8f106194b6622b8c5ea5a7199c06c8450a5732abc95c8c8694a704a452952b988ba320a951cbf10591488e3f787faa40f162c3974cd382f63ec2541c31d150532de0b7855925911046208818727860d62617c17b276d304e09486bf03821fa41804c1181aa08bc14c4c0b8232047c0184bfb808202ea5c8c48b0a112ade55b8181057d2de602b822096a7124c2724acf8cce2e42565c293157f075418c4ab78f2a2adc16043c78baa4b320dcc6fd0e4d02ae05581b9078e313a55bc69f0a912a463a392790629209e21d857f904e21821e3ca9f01720ab45b141b98afe2d4c5698abf17f61d7c1d58a910dfe06e456787830b060f1c2de85bb06360c9c232852315062adc5bc8ac683732a4437f86b30ebe157439288a70fda06e41c883bf23660c9c2bc8a8315962cb615a87c683732a4437f8a670c820a8453a81b9162a2cb454181b3056a0d125a9cb5317f70e249f04b538afe2d4a5bcc65102522de25a9c33116a52fc607f82be97d704ec2854b5387560efc1e3924f07221d6c64382ad172e2e0c5a986b30aba1bfc392931925712f76098850a979716b435ed3190e4915fe35e87830a5215fa5bcc595074a1afc15a830111e71fac39d46bd8d7a2b3c569833111e52cb63b0935a8373115422b81b9156d23ce1df838915221bfc1c88a670c82493c3b088f511e6161c1508a75162a2a0c15a8b2d0fda229c393855316f22b2a596ca9111ea23cc2c387c7068a2b2c0b38b2c8d7b321c19886bc95e74c8414c4ae587ae0f542a346bd8d7a0efc1c88af315c92e4606c829895e7493c1df83890722154c1568af296f305f4596c0b7270d2bce2c3894f129a2e440be80b7270e0a9c59f46bd8d7a0ab405c8b9695cb0ab45cb46bd86624ae442d88250fda0ab422e81e90b220efc927839107121cfc3a08b530dfe2b945c881750f8e0ad45a482a70d7a4d2459f4ae5929a253c39e858702fa4e242a580b7270e2de42008b3f01824ec256ec12d025602dc9514a538d7e0c020dcd16725ce1aaa055c0ab03722bec9b88b28837302ac0dc8acf26e22a7a0dcc0ab190e06e46114411882206142a549c5938a058c0b0811f247d27160408085247e4b640184883881e220a0dcc1b926e20784659856315ca2b720dcc1b90f06043a0dcc1b915e6153c2ad8ccf138a2bcc2ad8ccf03721d7c60886ff03c230440b68a52963b04a435f92a494a7115415382ad165a2f2c5cb8bf114a6327c06086511639294e9ea8a5307892bce5728af294a709ec35541b98372153c2b18a5319661e0c2de4b2d854e2c545e54b1d8b2e0e9415a83450fe61fbc41481c1111e10f409181290d6e0fac6638b0f8a42142a441c73d0e82152c17ec1cf24d106e61d582fd161e2b9496083c70f0605942de8883070e054c2b68bdd195e2e0c37e81b8961f0bf41d581e1163a2b741e3878302ca16f42b6815317ba32bc6058b0f16592f76359811320292cb61938bea963b220c579cc11054e2f2c5798b1517e12bce37f816d03c20ad45798344962b0c945ee4b0f82da078415a87c715e71fcc44ac7ad03290bf644a8a5315ca4b043c185bd070e15b45b981b90dfa31f20dcc6410ebe07840dc872702de22bc65787ad05f906e63af81e10c8206e2575c8b103292b9615382ad17964e6c5cb4add99663044359811302da1bfc0c988b125a522561d5889518220cc41e34a539106320a44ac75f03c219f41dd48838f0615ec2de43bb82da1bfc0dcd3630329043e2bd93368157043c0558afb165a294c1dd939b055a2b72055c10f037202ac5698a9f110629d415093e314cd220e569856103ca1d849cd8a670c82220c55b84572742217444887270e521bf43598acb157e15c49034883a69e459c56584010dfa22549a987268157043c64393e525ea0ab45b1856125722174948845d03ca093417e86ab187230bc060865101551ea602480ba8cdf4da40ca410f83721d840878a9f189e2fec57d845d02e715843d4410f8ec219bc5968a5315e61bfc087854f0aba154c58a8b2302e60eee1538ae482e707a422e8af3269e2c3c060865102e60c9c57582b5163a059c44182c122320eec0b44b1d874a16441a287f30fde218c44785b10d6e143c6094173a69e2c3c32880c115e60e940f4845d0b22493c39f873d17ba2bac15a817310b616c42878c1302ce15242a5848b08022c7421d86bf2719304e1d283450fe620a40e0843d024604a41f5850b16392f7692789238e821cfc9ec4921849e0a5a087c45d021d19be557866f190d1af61d287ed0f220d1409182b3062919be2b0876108ba4f6a0dcc1b915f62cb452982a7055a2b9456e93cf14a62cb41538455021e15742a98b1516460cc457285a127be493a31ec1cf0a9505ce3f68825068a10ec0b384010a95043e37f83a503d20ab4153892312421d842c885af0cde4c7442d885d10da18fc31e87ed1122043c0b9832515d6))) (q (q (ReplayFast.packedGroup 6 0x50fa603cd2d0466339a586cced178634b4a17875703b61d140e48c07161a108c210841d0b7a39d4228868101de5022603c1db03923a2c21280ef151d2c364328ced178634b4a178c2d180e2c347344c2d9cde2c362128b0c980f2f0c316860b10ca33b45868425084e3a142f886790c4621dc94f86430e323a5a586c1db039203bc6844813885e0024409925890cb33b45e18a81000234b4a1783ad0eae076c3a283ab1b523634a288d8710ca10942108d7708a236543408d9104b609ec33b842f0172360c6038c2d06c62c32676cd2d046a2f0c6d48d7f1b692f0e5408daf000634b4a178bc3084a10847788ed31e763ac42179259102a20742048631285637ca5e1cd2d046a3a4401c8d1c950334b4a178ced178636bc11a8a811a0639a47458cf7289221ea540cd2d046a1d5c0ed8745039210943408ef101de3cec68e867f01be2a025e1cced1a5a1d5c0ed874503921a0c5e182351a1202cc077825b084a3a2c6f2867904d22dc25e1c7570e8a1a0c6768d2d285e076c1d883ab1b5236346c38679084a10842288d951b2210bc3168bc3185a0a74a2b4d098eae1d143418d2d046a2a3c33c8d09150218bc316944d084a108475e80df1a192a3e7458a8f08423b32684cd2d046a1d5c3a28683285e17c433c8a811bfa191c440925519ee1094a2f8ea101be34226fec3b107562ad614f82a9175d2a3e3ab8d2d285e076c20084530e8a1a0c7458ead1a2e1094775867d085e037c55a4a8184660ebc1d58a9d15025114547831d1bf9517e305945d8be24a52a2cc60b0c45515e2f8860b0cee50fe31193850c8d4a2e2178ab490cb10942108d951b2236bc316842f01162194409840899db0f6469683af076233b40318235046250fc6d4860928ae0f7a676c3d91a5a511c6768d1728820f7c40392550c4619e468e4ced99da51641ec9447113a201c92a880f0f32517469683af0762517c3118609251608c2a2fcd2d285e19e4758545d99da51641ec9447113a201c92a880f0f320ec41d580590c1601dc311945b854e0abc5d354599a5a0f64a23889d10124a7c4078799100a497ca178ead285637b402c820500ee037c775841d1e763b3431782690b7e0a9c3234ced87b234b4a17943f1b523634676860b113a515e40392550c4619e46d754559a5a098c12d82651be5514e38c88baa8a300fc01c8ceca89f098c132825b1bc951366f2943b1cdd4a9e01c92a707c1512ea10922c9bbb098c132825b1bb950ce31887d504952a3e1d683af151e0ad45404cfb8f321e2267bd42f1cd2182ca2386230cf23a42673c23519f6075c0e48d212866339c027815a99cf33dc11a944125c221ec40683e10996339a67bc235006600f4673cce7248a1754a1c82cf19ed3856a228e14a85709e412dc3ad075e0ec412d942b04b1511ea238e8b0bf63ceaa24c7970f11511e2f885f51d2150fea1f85f70bea361aa1fce8b0c0636a2a1cc3ad075e03fc1634bab855e0a9c5d554339a421b6c67d5431a88a50bc16c803f1c0e3864a1c8eb784e248b26bfc7570e8a1d4c11b86831afe1bb433c86db190d35eea1783ad07623adc74b94451af6386401f94330bb650e4916826304d650c2a1cc60b287150ce01f83ad075e0ec4118801f00c633dca1f922d04c609aca195445875a0ebc1d882c1057e17740108230a88702441305441a85e0ebc1d886090c1608c40318d08a87f1f04406889ca87b00dc37a4e5f875a0eac91682d705a2098c6b394231cbd50ee1d683b10c72026c13054398f76495494a5437901e1e6403c54358c5e21a2a19c2591bb550c612d8ddaa85f0ebc1d8942d8c3601bc118542b8bb6007c11843ed8c160fb2a13c501283301941fe5417811618c42054dd7875a0ebc6e0c1090d420b1a6ddc3ad0762505a6b9c0530c0a491a696cdbb1a5a35cc6eb8dc09ae750646b994270e9a0eb43a283ab04fa50a61cc81af0e55509ea0c8d73075a0eac13e839aa84b17c49414dd785da375a6ddcdd7075e0eb45f88dbb284a509c1d694191ae60eac13e8398a84f0ebc1d68bf11b761d343a283ab2852509c0d6872b073550a61d783ad17e236eca0c8d73042e4b34a13cdd7284b0b546e0542383520e62a0cd4191b760b646eb54218f8220341ef541f83564892a0ec60b00b20fcaa0dc60b25c1425e2809096a8330eb41d78bf11a5a0bbc6eb541781220962a0ac051248d4fee287815c88d711ac9fd541386ee228aa08c3a50dfe21b2a07c36b06ee2fcaa06c36502521afc15a831d0602228ca05c7e30ff15026a04940b18b6116c555540b88ba115c5515409955a317422c8c80a80f00fc9bfc3db26fe48b224cc5dd07f61262a02c20d04160a5224cc4990a19500e3bc86828d371a7c34d54018d760ad418f82fe8e4f1bfc39350519fc245941779050924300c49908920a7ff07840ca53fd852e0a6412882270bd911d60fe847527f71dfc32441cd839a15329d8c0c727614fe6098815ca7ef1cfc9fac74f0d054fce2a986fd0ec207949d083830d79209e0f480c1104e16c29f8c1f7077d4fbe02b803900f24fb62e683dca7d7061c389854897971d845e553e98192032c01852eb8eea4baa9f3c16d27cb1bfc1a253e3871a4ba29f0c5810eea0e3439753df8ec2154c2d753dd8ef615ec2dd53db8e8248a414c53d58d7e04a418153d383f64e1e1999386a7a3) (ReplayFast.packedGroup 6 0x3c2c29984ad1da23a3c20c8bec963335942648f4495873cc43a587430b3a166c2cf8bad0aa2157c5638c95163202c456184591dde1094747872f14fa06a46b24bf5884e1d543a18bed9dde1a046f98dfc97af16746314bad8b3a166c2a9855d19492b1e2ce859b1952154466148f3951623ca559c51b1087210c4034a9788e61a22545c7550e861a0a53ec4cb1e8929c60b7819091e716746658c73066233945f6876b0eaa07742ce858f0b36167c19b832b016629c415382af175a30a461e8c4117ae0a649b786510d7608744798bf494e3167453882a5152d29c63aa81dd0b3a163c2cd859f15662b0c5388a7d158e194414c936f0d76087454588f3a8021c0c4794bed8b3216745f68c3f055e02cc5624bed8b3e16642ce8c970ca2166c65e87430396163c1938335078a0e1c5f68cc706ba303435d87651bf31c0c9db8b2c999716642ce8ccb170e33141558331187d332e3a587430b3a166c7038cbf1bf23bbc2138f310aa61cac6654df988aa37e2703ce0705560a84198875503ba16745d6829904663cfc1388dac9c0f16745b54dfd8b3216746384df99dde37ce2ce859f1be616746394df388ae315a6f6c1eb0ede1bf42a9837728264e4c3924de78202128a6f0c59d0b36040424e4ddd87ae4ab2547c623151e01da6edc06507f11ca63b087289b6b2c5c588c553162107ce23781f29b5307dc19a924e9b47082c104823c915716442ae86ad1156365698786e695ff4d8c57f4d918ef21bca6c6c32b062d35fe9e686229af717d46bbc6e10c49359e02e821e9ac31fbc1a24d519aa20b6416d8f4c9aa33d3c1778f589a771d3c3404d31890a00341f94d2d8e121512676c5f119da4ea4916415782ae051c0ef4d27860e0b0a690c6d12691094e129818306a534762a092fa9a2f00fc9c64d0d9bca0a0c1f84d0984f636ea681c603007e48b267fc603280d33de41182d11c052a3e153821e9503200445048658a66121a411c823288e21946c383ad075e0ec41d582bf17e20b040138d270bc609846da8d77150233dc1ce839b035e2a3c6d187191b5d33de6da8d871a4e1d341d6874507561c54a148a8f84c636bc3178a8f110e192a540cdb51a4e0bb46c14865a88e375c1f88203075a0ebc1d88a8110ca0afc16080270d1a178c2ea826119fe3a5c6b68f131bf20f2496684b50c5e399416f8e450472348467b8f4099ff2a041d783ad0582175467f82e7259a0b8469d4cff875a0ebc15f82c10baa178c1d8802704c2219454083f10e9a1d5c3a28cff1a624b343968d3b1ac21a0c38d82830cf22f3a67fc3ad075e0afc16085d50bc60ec401382610d1a2194a238cff259a0bb47244cffa59a132c1e483f104060bb47108de1047218bc67f8e5b19ef1e8c30692de90cb3d1c5408e911ace132c43282e71c7d2c3613c8dba90cb0f241f883ad075e0b042f1823910ca347479d8df300ae1e8c3068283100a2136924821e9047208c30186011d2d208e4268a8110462c341778f4099eb18bc3234b0d875a0ebc1608dd71aa235b425985e310ca34c401f826526fd2a3e406927a95030eb41d78bf090cb0eb41d89442909b0eb41d78bf11046375c4328d51109a12cc6b6484d807e0eb41d783b1057e0b0401385e304c221346984865904600fc6eb83ad075e0ec417782bf0582009c2f182611bf23c4c25a884da77a2132411c3ad075e2fc474b82ef1a7d0fc6696944507e22a0443288230bee08446968e03286235ea1f8c4251a5a0fc4131825b1502340c1f8826510c90fc65408d2d151e219441185f719ea2c3401b922d0f721f043dd92650f2e49541f84b0d961a219467b803b150234b41d783b11c3234746b38063287217741184cf7904633d443285f7245a1eec92a8bc299eb2a04696942f19ed0fc630580590c4601dc22d83f0961b2a044328d2d19ea50ec1388b0d1a1218bc6814d0990462a04696942f28ae33da681d4451bb533d65408d2d285e33d467bd4451c0d33d654088231a5a2c3467a94570c5a51147054cf584e22192586cd2d15022a3ea228e0c9503219441185f7151e2a045868425084210a467a922d0f7a1eec94f925519ee33b475e8ee50fb61c6477c4cf7961a219454788230bee48b43dd925519ea2a042128bc31de133d65408421084a2c345478865104617dc696942f1d623a8474e86770c5a30b63238c2d111133b63058c078cee188a5e1c60b19cd2a065478865104617dc5e18c07245a1ef494f8a8099cf19fc3114c0797862a3c43288230bee48b443288230bee50825e1c8651a5a2f0c11b82cb1bb92f0e5478bc31a5a098c12d8865104617dc1ef8c0719ea09ac68e4c07901e1f0c696826304b62a3c43288230bee50bca1e8de704d6397a5e1cd2d289e2192586c86504e25152547c865006e0b2c16c8d211a5a08dc7224a8190ca208c2fb8e91250618bc316944c904734b441182371c7621941658e1490473cec4328d2d1046098c1358bc29047345c60388231d162c3440787c310ca00dc91648239502301c696942f1d5a345c432803707b210942108eeb1d9a10bc5478ded011609ac4118408951f34b412d80b3151d208e4328823185b1f0c9164c0790ca17f479d4bc384b637b2586c865006e0f7a540c62f0c5a37b4a1d8ecc90cb2f0c5408d2d19da219458680390bf6345ca208c0704c609e467a86790c5e)) (q (ReplayFast.packedGroup 6 0x12cc5ce8bcf053e4a9a5e4c1dd0eaa0a642cc859b1cca2f2470a86790cfe397420e8ef49c2b38545974e6583ba1d5414c859b0b3e2f246fe8e5f8e86072c72e81a9016219e41e28b9d15aa0aa46284e5d9dae14cc7874bc9972633541508bc89c8b357c6b58d710e321d2c3a1872b1c8a397472f85551cca02c46b580070eaa07743a181cb0d0619e45ce8ad505520a7c6288bcf249e08cc14c4e659ad6001c3aa87430d0619e45974e5f9ad6001c3aa87430b361a0c33c8cd49cbb35ac00387550e861664341867919b1396e70b8b2e9c8b357c6b580070eaa1d2c0ee8743039609f413c80b31a7a1cbc14b8683078a1c7c33c8c51179e0a8c56a4e3ba79a4b82710c7190d6938662ce859f0c1a182c4f04b8f971e2b6a70bccd51c2b155466c4b8f8b32166c5ca8555171d382e35a86410c4d381e3068057043d09b6347871b04d937c62fb922c9bcf054c6c04dd589ae37826d6c60d0c1635966ba83ff1b1d34c62ce859f0c1a182c6978d1b87fe351a672c59b0b3e10bc62c4c5f8b3a166c2688e149883006492345cb8b961b6c36c8e348b973cb43708e468b4f16642cd8c7d190631ac2aa811d161116962e585c51a6114d62ce859f0c1a182c27acdc507fe39b2279c5370a6a4a9221cc5990b3a163c2cd859f18be320c63e8c75087210dc2d385a50a6e14d427a84f325492c662ce859f1b9e0ffc75349e19baa0ffc75a49d78b3a167c6ec83ff1d7523ce2ce859b1bcd1e162ce859f0c1a182c325cdd107fe3aaa23fd2550c3d11f607f82c488130114922440398f6115c62c40898dc6226c43740118b321674638845718e5003e2698de0800f31047688f3f0c5a388474780071e6200447858533095a02247a2868f090e003c002840b018b4a241f140898c5a20dc41c881d1016102c00183e2802316742cd83d7255a385c70c859d0b360f5c9568e17000e3cc479f8e211d1e17ec6208ed10c5a378408c84a509463d142ea871907b6202494f864b05b2098c9d58dac800f100c0038f0b09ae03146b2400798823b4400380110f0a20142018f3f1c423a3c2fd862d079a23cc0448d6509ba3d1434788690c122c62044cc411da2001c0458df101123d1416d82ed05de385c72e8dad04fa0d2496685d304bd001e3c2880f0f4a388474780071aca00f420184a511e631047688f3f0c5a2014933840b018a3c2c23f81150a7210242a783cd19ca16647a284e90a1e14ac7038d1b08fa3abc27c80590872004c4eb89e10ece22f223ec59d0b3e0ffc1fc8dd300aa080c00940c58b3a166c1eb92ad1c2e0b6c7a2400798823b4479f862d1c423a3c3c2880524ce102c20185fb079a23cc26b84dd1e163c8423f847d09e203147578007007221a468d860914fb019495847858806129479f8e211d1e17ec1ed44038b3a166c2138eef14fa382c20187851e160f5c9568de11c2e386670c8f448f0b3cfc7108e8f0bf623cc23f847d0f0a346c71d8e3f900a0f6a71dcf3f1c423a3c2fd8c411da218b41e6859d0b3e499c204842f1d5e0ffc0328dd32562080c30488688f0b3cfc7108e8f0bf63104768862d079a16742cf8039113a20149338409085e3abc1ff8dd30406015c3c2440394fa3104768859f0806315253ecf3f1c423a3c2fd8c411da218b44798a7d1aca3784785847b094e3c840a88d1b00722274402880f24ce1e64205800b00f138862148e209c17167c2cd8c8f0b3232ac3aa87431dde1a047054e219c7638847858f451e7e3104768874b0e86166c798872b095e14cc38c8cb09c7738fc7108f0b1e8a3cfc6208ed111e61d2c3a185990ea2166c79086eb1c761384798872b0a661c6466b851519a138fe7108f0b1e8a31047688f3f0e961d0c2cd84db1e621cac71ec5330e3231fa71dce211e1623cc0ec81cb1e4205742788e0d1d5d38867a283d10b3a166c9568ccb1c2e386616d8d649c2b127430c80190baa491a706c59d0b3e376a705c457195903162cf859d11e613c475783ff1ba6080c6208ed1079a0312703c15905ce38f2665c4d91bc131062ce859b0b3e31047858ccb1aca040425185e31bfb024c20b4df38bc6128a665c59d0b360f546208f0b255a385c079859f01263cfc2118421082e3cc474785d3098e17ec01e83e1101e1e9408a818d05ae37cc72e4c418b36167c0498f3f0846108420b8f311d1e174c2fd84ad1882359407a803d07c2203c3d28115031a39749668dad05de3d12620c8f30b3e166c20e84210126105c2ed8b1908463cc474784ad1e7e17ec2f385d3185237c431787550e861a0477783d50e96054468d8039256a202494f8ccb18821c54397864b04d637ce9668dac999716642cf8c0b00aa502406e88b298833cfc6208b170e323d1258bc5990b362c5c6588555196931060d480b9043631046d64cc7854a2f2245dc5fb1175310672e82eb1e8930a62cd859f013618e420b4c0da5b2320a5fac01f017503163c2805507f1030e06180c50f092fb644586b48dd3226c3744bd78b3a166c6ee4b1b8b3a166c2cf83f707f2176c00f8416963316742cf8f2109e20fdc7574ac383b2072c27084db02bd23ce5fa8ac311e62c646b28e3d05ce3d1258ccf310b3a166c08e8b19160215546374b19823a3cc43a587430b3216742cd8cbd1636156c3958cc895871d543a185990b3a166c5eb8bf51e622b0c65e8b191bc2) (ReplayFast.packedGroup 6 0x2c6e6de84d585b6376221cc49d09aa10e4538c4211b9113562e4850f0e8616743a886eb13c231ac63a84d509e2373221cc5c919c237446ec850f0e861d4436c86eb087127866ec86d91b9d219612693e2893b219424e89e105de3a6a4f0c865093a04342ce859b09964c141eb92ad05ae387a432c49d10ca362c2658db890cb21944f084cb046637624f0c2331b89219608689e110ca37124f0c10d09963764432c23525fd127624e84a50baa18642148864893b10a424e886590ca3ce425b8f0690cb13242588f16893b12942ce859b188212723dfc4c9097a3cb23c2c0350f1117262e485f113c117266af8d651ad62c642688ce709b60f444eb8785094a17246728d331a96003c01a810d0f7e08cc97f47bf80a618143df8dc71ba229c458d879f1b9220d44324d6b9a66352c00785c9021a07640e593fa94e31efc08a818d248a09f45384d6589ea0f246af84a51ac9357e6998d4b001e35ac6b98d5f09e935ae6998d4b1ae613d41e48d658b9233943d1880724aa14d494a89e09a9716742cf8d649a671724672853513c200dc2fb929504e234c643e87c31be127862ce859f13c113d62ce859f09e9346e07f81209a170fe400a92468f7f03d407987bf19ce1a846854a718b3a167c69847bf8b3a166c07880f50946339a2e4ce0d0b911e162ce859b0d1e1a4467392ad1a1517266e385c91a66337417289d68b9308d46c745358c1a182c29a8ce51a66352a29acd6b0a1e01cc0ec81cb0a6a04340ae45358c1618344eb800f14e200dc70c8d6b0f0a17042e385c90db236b43d1853504e248b43df888b1c42346a6d6c5c10b8e203c40588070f86222c92a8e0b245935ae305860d1ad62c62685c59d0b3e342a6b5c60b0c1a35ac6a5ccdd13ae0b941738d4a9ad7353c3048ce30c1618344eb860b0c1a0bbc53882331b8d357e26589d69a9f054c21a4d4b801e29c2699ce0d046e371a698ce4d07fe370a697c809253e190a3c2c60b0c1a275c305860d095212ec2618ce70f0a375421a4d1b88521e12685ce0907fe36f2673c59d0b3e37341ff8ea499cb16742cf8d0b07fe33ca671c59d0b3e0fda66ec59d0b3e38a41ff8dbe991f49243c94a718b3a167c6d64a3f812209724fbcc8f0aba327245ec53319c919d62788cc0886b10d46b544f98bee339a21ac007001e34ac2fb86751ae210d46a58c29084234cc2118d4304d6357c01f9452886b003c69582010cea35c421a80071a6217dc1e687b5101a13e46a784251a8621ae01f83de89f319d46988d71086a0f342e7929f10d6495433b861f0c8613e438c8d430852357a36ac59b0b3e37f233ac62d0c5e352c6148d3288ff17dc01f83df101e1f0c75b400f802235c40088435000e17cc698800f0eaa1d0c2118429084e352c6a18d6b0d02353c1e6862d0cee19d443584f908fd19d62ce859f040627dc697842f1a3513e62e787b5253e203432186ad07b510d62ce859b0d1e1a446aa8ddd1a690046003800f09f200446ea87430ea2109c36a86ed0cea10d47218f0f1e961b6c2598e3b07b519d6003800f084e13e400887550e861a040d587510dda1e2c3a187510dda003c2a780070b9616642cd8c871612320c63e86750cee29c221ac7550e861a04003859d0b3e1824305878b07ee10d23c5c4dd26291b563aa8743084e1a042148423000e13e46ea87511d2a14d47138e7f1ce639e433b83cf0c5a1bb474d86db0d1e28fc43488730c3d13e62f885f508523a52008c00f0356375402580070eaa1d0c2cc859d0b36167c008858d02421c542118427004e008407f814f0d020fe436a87a904c616642cf84f9079e502477a8ec11c1e3a8c31682070d2a182c3c546d583ba072c07744f98b3e3c3c76e8ec51d4a19dc136c42f18b900460078dd5000e1d543a185990ea2167c26e86eb084e1a040088f171e063b7436c8c0c8023003c00883cf0ea21d0c26e86eb000e1d540ee85990b3a072c2cf84270d0210d41fb83f90ba2182403292cd275609e407794091dea3bf4728826d1bd110d67518eb51d763a9c33b86d9190d00463a8800f0e86137437581ab0a9e001c3aa801109f213c47968f27084e1a0477184350cee1b5464344359e4e338c00387550e8616642cd859f0d023b8c33b8b0718ba320463d816f086a22f2008c7550e8616642ce859b0b3e31d45808c5718de31c43b3816f032211543408010998f18b44344c15840a17c4a1a400f8e961d0c3958e45001e33743a181cb198e0f1460a4cdd8e8609f40d481690741331e7a58f390e3e399a60accc70e321c7460a8e62998f3cd438d8e59182b09f40d483a097930b0c1ad400f9c8a001c3aa874b0e86072c0e98683001e331c5e48f3504fa09e433c83c51cb20d64628835f1829331e3aa81dd0e86072c2cd8cd504fa09e41e28297198e311a5e4c2630b3a166c5e486790cfe386477a827d04f210747318df71dae397410283cd07ae4ab466588f31c363a54346833b0bea50ca5e4c59919b238542a8811d1971003e3aa87430d06001c3a88bc90dda072c3a1924f001e19e47a58e430db62e7c1558c52801f39940e58743249e1d540ee85990b362e7466a8cdd18a238542e5829d001e2f3c72f8c29052d399679a8f391c7219e436d8cdc97931d540ee823327560a642f785d30baa181411c88f317923cd479c8dd11d123454783867900ae)))) (q (q (q (ReplayFast.packedGroup 6 0x498c1f14d2fa16e3d9475890b91b9e18b469743519d1e1a941a88ecd884a181a1a8c31b0bde1d243a0860504721cb43ec8eb7084e0d4275bc38106fe0dcc597932518a10d462f7831b0c0a08e43ec82670466174c15682a11d6e3b348ed90f501221c0412e828f0eae1d5416a82ed2246400c1a8926e9d9b174c2f78ed11f3e3db47cc84c5012209743338ecd0f9620341ed4ecd9a66015402e8da91f153ade2e985ef21b23d9c86390ad21a613146e7803901221bd4953825d219601543338da88fb3461c3ec8b511f0935fe6bf83de95b71d243a0872d15b53a76234866896a3183475b46a58d4a174c3a48741084e109420e872f1d9a19e45a88b9d06721c6c38f8e9d20ea421c316942510fe221c92f9249101a092c6e7903b1ebe024411b825d20620a043338d332552017483e4e9d846608e48eb90d51d3a3e6a766c7490e82109c39784250d4a181c2ea823304722b6c21284271d9a3b8c7688f9f05da0b547aa8ed31edd3b8e8ed82ed05aa400c8918ed38656020a768c0570072373c402880f24921e6470382a700ed3b3686c90d30e3a2dd23e4c67916e11a962f787490e82109c212841d0e5e1a9433c8b9d0f92416c82f862d284a221c440880d24aa373c7ad823720523b1630686228f93174c11982391d5e3ac430680571d9a3b14048825d0502087c3e587c9101a4a7c6e794250c5a45f2766c60d050618bc10f929d28491a9618d85ef230e41ac8d882390fb246e47c2860d098a373c02b8805100e4a9c92492550d4a381c6998f8500ba464422192a89d8b43b438c90f29d6342f438c90c29d5f3e1c38c8f809d1f174c7578eb104e63a3c75e828d147d2b6e5ce8b5106ee0e0c5b0923b15b53ac675785ef1d463ac475e8679173a1c6c38f8ec5205a42343068423210618b4a1f4ec58c0a08e48e590cf1f2a3a766e7860d1d4d2d465ce8b511d3a0d949928b609d7b17bc86690910c1a181411c91c91f263ade01c8dcf151f015c402880f100e49243cc9255151d3ac611990910cf22e7438d90929d5f17bc830919f0c0a08cc11c917f21763df43068ead913a3a9e9e6945c9d4b025c12e4ea38e923a863a0872c9d3b2b6c9e88b9c9d1f3a3c139826721f93a3e8cf826921d1149e29393dc924350144904e85a5ba4ff2609c595182539d628a934e9ce71d2497342bb8bd20aea2d3c5510b4d38862fc8e20980f17c460348ab8eba22aa24cc0210931209e22c8826861b01ac1864e6f8ebe4d32736c1e5279d104638984109173145445c417386d605ca734c4bf1b9529c60f28a7089ab155426a4d7b8bea4caa5d6c60d1af52b1e5d68ac68f8b17c43e24e658aaa4daa72fc0d527b539361c593989c8b1614395453d8ab214f2435c60310d535963c0924e826f04dc6b24e19806e37c26c6c12f1b1938561b893e689a7134c84b4e0f8e164f82617c38d185d382e0f293a09c1315dc9a84dfd83f24e2a3d1c3c90f4516fe10285be90071dbc401488388ca220a008c10d0021374e0068dd29ba337446fe89ab06c6249a6fec36506fa240a6e8c98d138e0dc44834dcf8bea22726e6c6052599372e2ff83e09b8703ec0904beb8da22faa455c517115515d62ba8dc29b931aec1804dc78122023414b4dc58b5e15fc21e4dc3891636f26dfc7710de5316663c8aa908b231626dec17d0a9123c60f688f09b6b01b41fc4dad804204d424c46338c66105a6d4c61307f535d63ab874f0b3a04e42858d6b80d2077a6b2c229062d357e15682af16ad34ce306821e99e733cc16b82ef226133ce80a82d91fa1339e67382d905ae4022673cfcf05de449a670cce122720bbc7ea4ce185b20b5c8124c418b3e033c0ef4b1b82521afc18e82b509fa4ca45294a718aaa16b221cc515087120de42a883693c30ad417949cf8d1208fc32c8230917b0e4c95e465f8cbe17b2441c56d081e16f644185bd0386071c2a5874924d11e26054809d247d1e0e060845b0ca210f20ffc1ff0f0616ea380c09104bd1b7e3a087490e551a4e3be8da88b5707c41e144d582de13522d3c51111524f042d545a583d211649ef44d583ca0652241c1e3274510e63b3933688673b6c6148dfa879716642cd8c791606158463f40f385de0b6c6be40c39b6a2c4a02dc76726b500360068dcf00b6003c21a8d751bb20b940a98dbe80b7376424e85c900b6371462085f507c2203c3cc800d1b9e0b9c6df81590f1233ca02dc42509aa37340068dcf00b6136c6e885c91b9622f4538405b893a17242cf84251b9610846e4842f18a900362e4800d1b8a10e42ce859f086a332c2108dcd1b9213c462b842f084a372a006c5c90a1e14d43a187510bea3104006800f086a35d4100805b1b9a37846ea84a51ba21bac4f085a680b70f2c27884a707c2201493288350b4a21a43478dd8801b31042fa85c919c20f2c29a85990b3a163c2cf849d07c22014407880b24ca20d43d28845001a03cc26a8dcd09e2121424189cf18ae31c41f986930e02030c02d811525b61b7c0b781e503821e44438885b086616ba26ac59d0b360f5c9568b1a81e716742cd80f501e637346ee8dbc801b31042e485f5093a0f8440787a5100a499429a85990b3a166c26a8c6f18e20fcc2aa800d022913562a785c9021a0f6428784f11b9a13b426a4c41807a00fc0078d7489ab16742cd83d7255a37846de84d50869) (ReplayFast.packedGroup 6 0xcc491087490e820cdc53381ef8d621abc7778e4503dd3bbe53082af16b502ae0558b709dd705a45b04ee5a4d603bc771c0cf0cd13b4e5bb8ed18cd2323e06790c896ef03348644875a18a21d44014b518ede4e9c401485990b201da055c07f01562ddc043874f0e821bb45bb8b9f0cfe17541208c8f16a23af63c481a78e921d0411181a71947109c3954c8f8e921d045b182a5167e088c0d38b490e560c742139162973f07ec9274b778e8205a43a787410dda19fc3a4887b0cce299c9a98b5116ee1cac5cf80e50db6486a5cfc5b308ed2dde53381ef16ae0c8c357917a94cf2d8c1578a6696a3458c36d920c910f1d243a0887b04460a340d3872b035e02ec1cc8291804e023c5e441a7851a1d243aa87410e9e0e6c1d0817b034e221c1484a698e064b1a055c3310155295e01380ba86131d243a08b630d5e1ac40f78e4516b502ae03f82330cfe0cdc05583090f132ce41528b5686a30e6c1a883a08613175c2e987490eaa1d0414780cd0e020d4418483a086a3069c3c4931c815708e4119835d06a21c541d081a714ae02ac3578a6681570abc35780aa94af18142f791db21b22d447cf4887910e0d6a43dc87b054e0a9452d487b966e0abc52b470f81620e821a8c67f0e921d040f783098e56109c75e41ef96ca0abc534407f86a207bc184807f04d209cc3a083c10ba61d243a7872d0dda46dc8a390ef01220974146870f1da60aa4772470f84e60f0433e82ab055a19048ce8aa101d6090203fc35103de0c2403f46278446363203fc74107821d243a7872d0dda01fc5b08b9d17363a3c1da871b22f101fe3a787410dda0f042eb87490c4e1c3c5b283b5054a0abc5a59179168229a41ba82ed05aa2b7c7f4911525ea03fc146825500fe0902387c7410e9e1bb4313867d0e1d189e1e091470c4e2d941918b9e86130c2443d90a70e362dda374c6bb0dd12dde13987490e822b6e3968b7490f70c2483445cd88b22dda184c7490e821cb42ea85d30bde1814119823910f609cc13491b7230a42fc7c190ef0072015c048870106122b6c6478c5105521732647c03904e617bc38c91af084e467406f85cd80ee173444e4adb84e6174c13490ef0e021d2433e82ab055a19048ce8aa1084e02c4238841d235e2bf4626855526ce311a43dc7490e821cb443d8adb191e1c6c6514c8f90f6323c651c33119453ade98785b099472d94157837514d202c456f4c8f8cfa482c43d871f084e4872313c67d0c4d21ee8db887b173a1abc5edc337173521ee33e862716e91c3e38f871b243a109c9054627a36e467438c8427235d07be1a891b503de4884170917686131d243a083c5264a0c940e181fb01761c3c1ab41ef86a246d40f790a4851f033414941ef8e921d043968219244207bc1338eb722120aac156828f078a4c940fd864c851f0e04550837f01622bf20f7c219046617543ab87490eaa2b6c43d8b4b0c4e0a941578bdb191e0a3c1bb8a6906ea0bb416a8adf204644dc0bd81ef01060c240ef4c8f86b2073c1494bdb86ee2d0243dc741078a4c940fd864d038e070c86b8749052644241ac8283166a0dac5a0462796ca0bb416a86af204644dc5b1832d01050d4664783511da209a413985d30e921d043968627194640d2313c74f0e821bb413482730cf20f042f7860504323b8c5ed82a9053a21ec3138ee584820c8c0438ad28c4f08d4146862690f72f347478bce8c4f3da487990e70db6189c43d880d1b9d2f6e2eb85d3189e3b4c18f90f317b602443809375026e4ee2771c60504d209cc33c85d30bde44f486f809104ba0a0414683e321653b4e62886af189d2cf61518b3c9da319e43a083c116c21d243a7872d0dda2e745cd8adb1d1f1abc191914a9947024412e828d0479323e647874106a20f043a786ed1d1e41ac82b90a904ce0ed436d903d189e08f41468ca29d1f1d043a4872d07823a3c75b82ab1d9b0e046124eb187022eca757c2e122153a3e3a787410dda0f042eb85d50e9246e48a486db04320b3c173911d1ff603fc23e82c3026e00c40c1835904aa328c627829d1799328e15582a11761323e1a8874f0e821bb43a4872d0782323c5aacb5706ee2dd25a5cb4b06ee0d7c5aa4b4b96960dac5b24c8fa372452436d8b9b16c60a9418e8b3f1692088c45b488782060b0a352c03900ae381c647807686a317542e985ef0e921d041a8867f0d4a221c3ec827304d240d4048825d0502199c146902907c6416c1f2842908421cb4836906720be1c6465c8ca309761324257842f20ca3e9483184d320b9221e2e98605046608e43ec827304d23a3c3068eaf1ef2439ca2e809110e6221c12e4eaf8cfe174c2f78b5107c63da41408a3e9d1f42dc7b280df1b9e00e4407879900f51f6633f8b708d4b19fc2e985ef0ba21d243a086a520d61f64133903d012209741408667051a40cc11f83e320f210a4210872d21524284844871d194610bc83f8d2f80ca0fea1f1c60d07c51f6633f86a515b641aa352c31b0bde1d243a0860504721cb43ec8eb715b50f8e311887310f64924406926307bd0d4674786a506a209cc1348ecd0c0a08cc11c84270cf2174c2f7841d1a5e0f8c7bc9189230645f487387190c5a0244321825d10fe221e14092491c0d0f8e33c85d30bde2d447c38f7b1f023abc7b484c50c5a0244321825d10fe221c1409249101a)) (q (ReplayFast.packedGroup 6 0x16a27c4d37700f53dee42f885d113622443738f798e6a4b927bbc09504b93dae64586b118d93d961388f6a9e273d947894f6f8e4a22c40c94f6ba1fa099484841b9a65e06e27b3c6ff0685273e07780cb139d3d96132827122053d8e2218d2f047d37e62c98df886331d9c2d8413b82760c62394d3c70e513d663b386af1eb13d7e09484fc95a70dfc5694f598ac2382c1c1938888fb11f49c04ad38d5e2b4a6fcc3a71bf13d3698d85ae9dc7088c11e432986521bb2670d2970b5919a667086691e9a429a679ccf321263eac16d90469aa335447714f4f80ca11327a6c2db05de412a7a3c2a1055a29d27a2c2a1055a29b23e5c7cb1acd3cee3b0855d0b593b4e2b685b69da315841be88749d3b2dbc22b87890cce2d9a673c3731d792cf63b7933f100521ee3b585b08f831dac2d4466999c23eca322cce71e7515f6294857d0b75173e1ba8ebc80ff29ac43d8a65167a2d8203dcf4f010e176403f85cf0cd208447a7823f04e20994322866701ba17bc10e8225051a3d346d49109006e43e403d879910fa1f04a2c4c8f807e0f8249dc0590fa32164a2c47cf815a04ca3e0c66704ca09c4108821d046e08941468f4d1e8a36a488490f9006e109437a8dcf21e9173e7a780870b9d1ee638f871b22e9173e2e78b708c8b084412145cf8c8a11542ec85ce8f2f0dd443a46698ba619142e88e9d1e9d19163228f4e8b9f01fc2e78f4e8c8b174c2e88ed28b9f174c2e885cf050219a42348c8e8b9f084411f80dd0ba617443228e9d083a1744221821d0bde0a342e786790f2e3dac7c685bf24be1ee4916803f084a3e223cbc037245a1ee43e0925f0f2e01dc02c90f70b7e47722e7c41d040217bc49d8ed11e9a3e2c7ce8f8f0c62182c2df87cf0fa249542e786250d4e3e7a768c037245a1ee43e0925f0f2e01dc02c90f90b7e477a322c0dd0ba617447688211047e17bc33382251b52191433c8f468c8b48247c991e1006e386402c86449eab037c5564f3f9e7e4924439945896b304ec18b484d909a1ee252fcb59055e297a7a7cef916853d367b6828d1ecd3d1e1408211047e3e44146803721f648b43dc925f0b7e47c42108f41238d3d1611f828d21fa19fc8844f41807e512a783c62f0c8e21fc444925f0f8649749164b439de22d0a6b3c6111acd2d0e3e48b7094b32d0c1578a589cdf078c1be88a29aa308446a88f5705ae3dc25e6c03b24592b4e2b08e0b263239ba0cbc5611c164a5c0cb4a798ec205ca539c4d7283d07be1fd80d5052501fe3a0816900fd02ae18f8a7880ff01fc0438ef10155069e5e6829f15a501fe0f78741255607bc05581a700fd29ae53982ab055a0a8453541a7848217542e985d11e0e069c3348f4108d229ca7a0c5d30ba219a415582ad08d22a4a783c5d30ba23b4c77841ef83de021c7834f3f80ba34ca79dd0811f520b6c8224f0781561d040b48ef19e0e3bc20cfc08f033d3c9e7938f3185560a845d34f27977a0a746104f21830e0d6a789d09d04d240e2785d09b0cf24272783c2ad05562a4a23ec0d108f93c0e3068e0724c2188a77cc74102d13b8e6a88f629b2b42441349036902f1abc6ca85b087731aec4554351955a0a7c5de41ef8e8205a40f7807f01563b8c77c85d30ba23a741a88ef883df01fc0558ee31df207bc1dc881683df01fc0558ee31df2174c2e881ee8f571f843d54ab58ede4d6a539cab5153a0a745394ef98e8205a4778caad05523082775c5710916138a5fac67923912f6e5fa8bda9dc71d040b48ee29dcb0ad46e44ee380fe02ac15082ad05562a4c1a88ba697eb19fc33e902297b7404c33c901096ef40945b1c679204d2d263ae86af0dcd02ae0558b70967f00545fa4309884a03ba055c0ab17b60c22443cb7716920c745b143098e8205a411e824306121d043a78087110e199c1118b3f16ee299c29686f2833f067c05d48178ba6174477247cb8f96205c3c34bdb86622f6a5cdcee30cfa2e6a771d0a50cfe42425edc07f01561f240438bda9abf05640a1850a97b72f6c6af823e9d7b07ac5a84d5f8cf219f484785d51d79110e221806f07f52f6e852867f21222f6c333878897b708fc2ea85d30ba2069c3344b3fa81211dc59f8b9b8cf2423a59fd40908ee4242443c08710f5208602c92a68613415c33c9054860711c49574219912e22843f18801060606d41db40ab81562dc20f7c1f501de0d4477140ab8e8220849558821015619f4184860500fe07bc44385d30ba21d5c3a7821916ee02c46c6812f26ea0e640fa82230696310433442198ba645e48a891610d5e03ac10c8f77147e00e4871862f1175221e3a787410dda2d8c1528b3f019a07d404380ef0433175407581a7048107be3a787410dda17543a48a670432221c5cd81ef22f12e6e6c68b77863e0c8c5a14821866201fc11c87c916ae0a941a88b388f931f241578a5c8f93357c52d447d81220a4a184c7c9015701fc3a0874f01562084376917706122e6c1918eea861320848bb87412442175c2ea821906122e7c16782e7226e408c07f847d27d20b0c1a587570e921d543a081a907424894395812f24fa13749764309a4421d3c3a086ed22ee05a4533832306112086410922117b61d243a086b10d5e2e047228b9c90433bc406e82391f3a08cc86b8057104217bc45943518bae1d243aa8741019a2ddc65183509de3) (ReplayFast.packedGroup 6 0x516c5de4a6d955a2a4c1528a6ca14f07ac7ce50a18202138a84dcbbb05462aaa5decbbd05463082831c36917e51db63b683b69f9f1da41db4bf9a33e19e48ce4af9819e1132573cae717f20da457c4fbd819601c27ccd16f0cf245b231ac63504c13dbe30983f69e63008c00f8015045204cc03842bba2963f6416d910c826f04dc15d4af586be0dd41bb8af49d3b07147b74e8f816606426afc9e319cf276c28a89d097cb0c8c5f24cc58ed21db46434c539836308c2898c18989f14545db4bb18ed207ac3a4831b16a22ec41ae90d095e303fc5784c4b8a2a306a0cbc1e5032d303e57b8c2516ba307a5f7c2831f792bc657893e8976307ac75e85b110ce2004a098baf86ea2c2a5afc3771d1d2bee0f1837520664efc0c74af18bd20b0a573c37506be2bc2569c37506ee2b9a4e7c9b506ea242a24cc08f011a077a1a5c10506960afa034c06907f5110e15a8a52860734bc6af4097812e077a0c8c9cf02721d040b48ef10322021c181807b010e07d40c88b5f08e21d5c3a487550e82086c077823f01961854118419195f601ec09c89cf15a60aac0438f950e9e189c33380b1032202b4050828d044a110c51b8bef164e4b7491f80312136078c15e849919b2303ca068cc48887021c06690c90cca064422184550e9e2ebc74e831b19cd2ebe2878bdd190e14546394afb8272273c3a081691e4d2b4e04389cf0e8205a409c8f31175e03348648ad3189e314c320838118a6312c05883a115f6109c2b091b095a73f3c0438baf1e62273c3a081690272033486484550162308457b8ad318492ebe4e78f311f321d040b4813914ce2ebc5d88bb30d5e1904831509b819a021c86492dd0e8205a43a480b10322109c05080ad051a08943978031057a0e627e7c74102d2307a798cf31019a021c86487410e92328a798cf990272273c3a081691e622eba7ccc74102d2273c09c82811e4d273e4e7874102d204e47cc874102d23f3c09c49cf80f6273c74e509784e243c24e7c74100f619740fa832b010e11cc10d89cea11f070c9e2508d87a2138a58acb1509d1421e0e7835aa10715c42a24a75a10629d41548bb0a1070a7c14e8a9ea0c704e403d9062a1034f0c1a04a698b2229a453848b18dfa156c0b788b0a0fb15c49f5507587ae4fac5194ce18ac233847365063a216099410d90a8a0ab007c06a93808f5705b4358811313c21eac0c7504b84e2409a43dc1e502da21ec93b8340a08f012c3265045a08a09cc13390e4a08b437c1349148a07709a481a4acb841a082c1078aca8f1307e408741398f124e0c09c50378cb2196c3a7893702621484808850b2626008c1fd4b5f825e0cac5af5031810e04bc19592ec827304e48188f88a067078c1ba83b69f133e245ab5031a6ee1e2274ec0871d391e263c48b7097172e2c0b0502d8416082411d501383d211642d8479786461e5a7c8c1e306fa228c540892e9163064c45892e49f1f36a428646df8b161b7a7bdc37511f93a961aa8ea506ad3dbe0ea80ee9ddf158c7b74b5d8eba2d7274ec21b04852e2e098852e8f1304e477c878896bf056c9d5824296bb07945314adb82da0da49644ad78416083c1894a678c6a28fa531c3830ac21abc7bd85ac94bf165429e86fd14b7212c4474a59a2ca45c42d9917492830c945cf465f8cc6197a49bc5211f1d24be3ae86ad0dcd04e609c865d16e11f261c18ad68e2f2dac5b9851316d104e609c87c90e2d232691f92988f9311c404392ae8e2f1d040b487c88cc3089403845cf863a173a29dc3d707a62504690892e827304e45b74191843608fa09ccef90eae1d543b581390f9203347ca866103ea021c19b893d016202840568ad9247e077c976815b02ce14ac0868b690abe064209ccef90272198429d8b730a2a2daa330cef91d3914ee03d86650cc214ec464876b16ae07ac43d885f10b624dc5b9889b074616443a487410c9e1aec190886d1d7a1b9c1ae87171f221cb45c549378e9e189c5a248c99f2a24f42f6453b8cc21994333807b0e9e299c52f88c90c4e296429d851516ba0abc531453b8d76115c29d82af03d60c84531887b1f22217a29dc3a708ae1dac2c887490c9e296c5ae81e90182209c094887b0802217c42d883f10da1e4427e81670a7611e42a68b5e82733be433086650cce01ec3a78adb1dde3e5449b850f16e6145c09c4eef8a1e1984332807b0e9e299c46485171f1e3bba56dcef91d3a3be43b585910e921d04327874f16ae2dcc1d181eb0c4e21ec5a2885f10b61aec190889b10da1b9c75e871706ba2b6a49bc5ed02620f5c1e9850c919323241578935126e17b209ccb69091a1424282813907f540461eb83d30a092c5610783d70d4217b2446c325162a088c4464b6796de115c5b34fd5929a253c2f64947928a251c2f64f918d7e04a43a4874f107e1f9c7c84fd185da427a7cdc21d27a93e56106820b051d3e4627e8a5308f20acc3514f8f891a4b42464c8c9118e17b27b2cf65053a3e527b2cba7053e2a4a6cacf651b29364619b8d909f133e4459c407b9f1e01ec7c48f9b1f9f0a7c14e8a929f3f036c0ef4f8b8d5e1d9c7c54f9d83ca29327cdc07b1f122d5c7c8c2a314b901ee03d93831f223e2403d8f998cba3e5653682a9174d3e4603d865d16711336359811309993e3e9c1807a961f04c45874f8d826214845c84f8b9ef6))) (q (q (ReplayFast.packedGroup 6 0x18b47a44005800a3a6420f8c94997f04040184c958b2e164464a840f18b6165c2ca845522ea148c62b4c9588aa33348ba8ccd0b2e164c2ca8cbf0a46325265fcf491e8619dc66685930b2a11542918d23197d33367a485930b2211547a186770d0a3332691c77f24e9122602c83ee800b00146db86030b2e16444358489100e20b423082ad1e8112262cb859122a100162cb85930b2a1644104804f1e8617d48be8d230cfe117c415882d24ca499c41a880707be000c0029259080e3ae476c83d300ca024c018810101fe3c5470e8695091145f601c80df0b2e1644230882d100e45e695a8f48a2ef1ddc1e0407d80fa4bb2029c05324a5196629286588fab08143ea4b3d83d62cf28b4c06f22d145d60fc85b89f9b489c1184fa79f4e0bbc16c8fcca2d3186c1fd516396ea1abc5b951618d9a142a821c3d7091e4c827d3cfa705b6410a8a9c65d24e2454c14a469b8d360b027b5cf6b0d661abc635469d8d3a28643588a488d3b1acc3578a128d331a7434c8758a2a7034412f515190d644dc22f514d8eba1bfc9ca92390e4944de4178808a22b11bc344510b8e160d6a71ac6fd0aae1c82719d2230685113e3bc844e8d7b1d842ae86b30dfe1af42d446c39c6a38cc0ef46c18d861b042f65103865e22da87ec337047943ee3638626a1f31dac87c4415882a114a87cc1e908ba16c232cc6c50a150a2632c8288a1bf503c86f4f6fa7ae0a643338f6e82f3046c08b83b12642077c0bc9390a1ef119496950eda80a00c4990806305310a6e105829aa1cb14cc63d466181021982871c32b2469437e612835f180943662ab847b2425435e097815aa1ab0f541e8842a83e74dc405c80b103e62d0a5aacb551d9b0dcc7664939927224f401840698bba01a2869caa518d21f961578c18836706d40d987e495031ff43fc87e70fda2a0418050b787264e72859c5850e61429e3a4873d0d0542960fc852d0ef6192281bc7790d111f4602c86790be21f427f1c62d04e25092593cccd19b2156c593430d82060c3245cc5511171313e3018c4e8afb07e42be4dad8d9236b2734c0391cd124de364893696b31b445ac4cd3871e334a279c59309e5318e572923c981f318c6078c830a2231d27bccc8118f615545834f6381d61a12607cc630a2e303a631cc6718d614546314a21944228b423d8a109b5301946d444a789563efc26084a72031215642a88088fab18c43ea85be96cf2d9c5b84eb7841a082413f4e8fa47e4c5a6b0cfdb1fda12cc7f14ca388521caa627c5fb0bea4292620c5f70bfa180c8ec4c37986e132c25a9168986f454c25b914c981f144c6384bdd9d3a423c0778c4100d12f3e2978bc5826214325dfd23f02c515fe2bf93b0977b321c1908be297172e2c0ad4bab983e2eac6104bb38d760bfa5d8c3b513692eae22b8c16831f1eb40c74ba9881e11323e7c0a10f9d2d46126817b07160d6257ec24d071a09fa571c1010d452b4e7059277272929361518bc1149a2eda55ec215010a090a542c6bb063e312c40bc767102d1fd63b385151d6e10e23f2c7e51b911fae3a087888e770e9435d831f056a1cec3f587f515073724540c1b706891e763ce82af176529be35685170aba2f2a536c459182d298e5408b488fdf1fbc70a422180ba08823f2cd610fc9031e536868508de031a52ac36906d62bf2063c0c714aa1d040b490b694ab3a3c0638aaa8f4b1e9443e48b1870622c2528c67f0cfa4882526c6af0eba079c191941315024cda525c52302bd23567bc8b4890c3486c90685b3243d1f5e17490148cb32eac32c8c368f3b2ecc1518bce8cb30a8c5e2428985122a5232bd1610db2459215cd15f240a1b6c9004289957a0a9453740c78e8205a40c880b9032229b40638a830cae064453680c727960ae46d181e915061d9c3a785b110c2219c3ce88010cb2038c039824314a2085410b8289014e1f5c46a813721964c4a46ac31f17a51f5e2d08c0e85130c8c14446598cb6030405f8ba915c60c8c81942b9818e29b4541819101720ae432bc50f0cb619643a78685206e085c7b18bdd189e0a8c62542b98e921d0415c8ca30d090ae618d85a1181e0a260f482a315a62d42063ca6d279629b45418e8f0322292c0c880b9018d05ce0f585b0818f1f5c6d18a6d0cb2195c5418e8f03221d3c06382170d0a2efc3b3828901564dd41918a4d11aa2a842f6817305722a12528ca6d03222efc34240c79d1e2a0c06383231525031e3eb823d14da196c10e81911d1e2a0c3b390a70c9e031c54947d794da4f2c5368a831d1e06443eb8a4b8a2a292c10b90b29497143c32d86590e9e2a9c3428f6317b91f5e0c880b914da2a0c74787d68513429c3b382891542298c52647d797622a4a144ca5516a1031e2d888671002216c3eb903316a2292c52880c706ba0a24122827e94db29b43a08169177929de53b8aa094db3a3c3a0816914d92efe3a4874104fa109c3974a839d1e2abc3a08169177d02ae54180ab153d2a0e1918a82976731441538bb2a1a3180c7a04dc58ec23712867c393258529561bb837514a9432e4ad82a31369431e3b48765153942fe47782a511a529de53b82a515a942f60fc8648a17307fc2138164a16f307c1518bbaa06f145c85b82a3189640dc60c50b78a2e313c81b8bb4a167145428b8aa7206e2a925dfcc2305462efa854ca6d177b) (ReplayFast.packedGroup 6 0x15ac5c881c50b7111462cb859518ae111e0e688830aed104e78f84c31ac50fd60c0803085fb0bf425f84bb09523a1c2a08e7c85fb3a0425984c51e02150478d41cd8b2e164462d8577099e000c002858f0b2211540e683d705fa122c24b89d918ce197c223850307ea1c342f6841322ce49a45dd81db019e1d645558451054e3202228c58f0b221c1c3bc8c850d5a320a223c65f0896114420981d522c217b217ec5950b2231c20e6c577081e11542bb82fd0b2a16440e683ed0006001428f8571194d07362bb84cf08aa16dc40d874f0e92111c0e68508903711542bb881b03aa1ac240dc455099e16dc2bb85090e8e1124358c40f24d111260e784490a9916de283850503aa1d3c228446b83f211aa2bbc81f099e11542bb857b22e915de40f84cf000a164c22a85770b6e1dec3ba881c8aef207c2678455217a207c2c080050b261dec40e451f894a3c2425984b71055133e2c98591099e15dc2ca8cbd0a3e00143588525199d16f6225844d0e9e075428645778b7a133c40d80030b2a1644417883907ae21e42bb8cc9147620b22bbc5bd1036115450585770c79282e26788390b2a16442808c7090f316542c8845524d2112c0e785011c12332241cc5bd1036133c417845505fa16442bb8c84905f147c35980048c7b112c22687490c790bf62a285470e920bf2388c18726c916f6267851f000a16442cb8595192e14943588c9e8a3f133c40d85970b2a164428f882f0b7a325c6488ca1091615cc69645bd8b7a20bc28f84cf1036000c2c8852108aa282c5068cb50e221c2432f8497106315dc2a2482f899e164c2ca8591197a1484655451f899e00142c985910b7a20bc655851f0d5e333a417c4cf0b7a00142cb8591105e324428f86af193d20be22a80031036133c2de8591105e49a422581cf07a6140438885470ae2282a417c81b0b7a1d24417848b210520be267859118cd20b624b865e8b7b16542c88c71099f21e42918005099e15b42c98595198215ec2c08ca50d5a330a267c523099e206c22a85bd0a4600142cb8595105e165c2ca8c990d5a20e464d4711889649a428083f5039e1534386c70d0e2217b240dc5970b2a20b4418840f1036323464c8591192e001441c8c9b0d5a20ba646c5950b22165c64b887988aa4292417c529191920b6418840f10360fb400180051e5e20bc291882c905f0fb4245882f1e1120b62cb8591105a324241cc775253520c626785231036133c1f68003000a164c2c88521105a32aa417c3ed000a20dc79e482d9e5e1314264882b9d1a50546b1481b8b26165440d8c6f0b2e16542c8856d081e325a40dc5231036207e2c9859118f120766328c7f0d5a31f240dc0050b2e16442b68577081e15c464886b319411a1e3b98686902b012c05d47db898a3c6a206c5970b26022c318840c8ad334a467744d38c5a1014925864288c3101464a8e1c80070fb4001445f8cb640da1f6c4550d0a19fc1f64407908a21e21f6c5970b26164462e8c81110631ea001c0030c0a36ac79e85ef000a165c2c98591009a10a42108f2f1d9e1c64202881f1036499c42b882d10fe15a423087db03160374131826b0c9a37ba001c3ed0006165c2c88e93080e20ac6db4407a4ce10142118e7087db000c7468003000a17547438e930b2e164433b883708be39f4415883124ca215c1f68e1d1cd6132425d8d4109a63a02001c0050bde34640018815007a20bc262881d07b620142038835090120be2ea85ef1e663574417881d105620b478d9265100e0fb41ed8ea90966134c78248158bde454440a83df080f1154402880724ca20b41f6882f1e1a3acc7928501099e10ac2078406905f165c2c88d22902b16542c884bf0db220541f044cf8b26165463744078b2e165462b4003800a17bc00184b3090220e440583da8007001468c854f0baa17bc2cb85950b22000c1f6881d080e132c93d8807105a117c33b8f0d1e4a3acc28084cf093615b4653481d8b2a164425f86d907b620564218518880f17542f785970b2234741ed8807105a367a001c5ef0b2e164c2c8881524ca20bc40e880508be0f7c33b8003080e44da68ec5d50b2e164468e8d9f88be19dc7868d691e4a134c7594d1d8baa17bc2cb8593105620b4933880707be000c2038d9f1a3a108c76184d31d3d346600291791a31367e2118d489a3317bc68c8d9f1e5e131406f8f149b3f17bc01c91511e1217542ca859122fa367c6b184cb07c23b1c40584cf108a146c78f517d8a823b3c44e880524ce101479e5179800a17bc79e9179097e132c78f81511ac545e62cb859122f20f6a763c59318c9367e26b92fa9a5334a40a88d9e9a3b129425f84c51e363c0468e8ec6a2f3201c4168db69c3b164c2c88e1ca2a312cc1f09335090144de79984231da912062c985950d1e120278ac5970b22118489b83da9d7305446a048378b26165434784af1d7220dc2404eb98b26164438c84af0ac93a6604980309c3b1c642b24db78cfa117a6b7c08d199b024c9344005800a3a64666882b24ce3d2420284211db110162cb85930c5a1012419c0770f3220ca1f6c5970b2a0fb2666cf430b22165c66640058b2e16440028807105a117c7a486771e8500160028d6f007a45e264ad26710a100167a180051db2325441585970b223d24691c67708bd333633f845e992b165c2c99267080a)) (q (ReplayFast.packedGroup 6 0x246a359c1310a0d1aa636290108a4f07e4293463f82261acc77743bb86e205b437f83a50ebe194422d80c10b2e158c0ca83bb088e1e9c31f87ed104a21b4354939526aa1e0c30787d48e4f0dc4393470987aa0f5c3848830994b199c1e983d501b2114a650c3d107ae483c8e984b3243120e61eb883899370f441eb920f23a612d480d465b8cb6112a4dbc17d15c924fe65089b7193602e4154893e99434ebc05888e10172327e50882ad127d326e05888e08e6703643994c99a4624c9264ac455085532464bd8d2114093236175904883ff17442ee81fe98b707b498e4c5786ca29ba569caf7184a2b4c5f94c4fa44639ba624d3d7159e376a620c779264d30de37f8e3297f33fec83582ef23712fd65fa82eb0f412fd65fa8fb705aa3e825fac2d305da41325d2c46922d11a6634c84a097430c8c43a4b9588da1a125a0d38301662dc259bc327262105962918164966b07942aa8f4c9667148496846f38a5a1dec11c86f28a833e9c2a04b0d89323e7a576d01f1f5e0b647e94a658e7e493a383c7071f5d173653285cd17292bae8399095096a3eba573c74f0e821bca54ecc41189e41e42f8907695070e44971467d8cfa19fc5fa467da38e19f48ec4a559b8e2fea51dc45d14f1282e0f6817902bd27869158bf88983130480e84bf204d130626084cb24352766314825c801709a4141862f1a66002c124481d8bc620721f1c5f507c526f62fa860d1afd220e32e80c690f309e451f484d8e7e34ea425c0cd053120f6067865b08da49a241cc1310d8a1494284431983d20c62417c773264d20b629491748da304e4341413b8da204ea415c82b05ae412a415c2712275208e71d8dce8a83150483d481f83ee435a40ec2511169206e1b582b5165a4f0c52947e38c1a35da3eec44122d11e9616c82eb05de3f2a3d0c7a105ae0ba488f47a19ffa0b447eb474d84460a621e4c6c72205074619893f0832b05b41b88194800b1df400241bf8eee0e54903418d9e4607446ce818d1caa34246f583c9037e0fc42128edf04d617f4141867d1e0d07461e481bf031a373472a418d831a0d743a687450f421cba0c6c3c9037e10a43d28d5706ba0eb40e481d107563c640d8818d15ea295457647a5875a0ebc5f88e1105aa3caa3d0c3c9085206fa1e4cf231e560f246f58d09161a39541758d9c87931e943d083c88f4b355c1ec882305b638423d0cdd71c220eb41d587a11b3a0b5472a827d28451e861d683af05de0b646ab8bf11c210f2677f868f09663c742fd83c907e2183460a8e3e8f3f16749d9479b87264eb2394c48b20f9124e3bf9114868305b41a041818302124c2a34723808632fa383c707099212f484f4707a146130c84c43458e6a0d1234bc7810781192e22c8e0a8c570e4c8bb45b99a5603cc6dc45b786d6038a04bc259012a025a2bbcc371ac115061088fa7224a0b5c80243438bf617d42ff9220824b04948dd42ffa31a466421791948537083414d41ffa6261a0a0dfc8231c0606fc6868e91075a1d5c3a283af07623a2c3418679174a0ad45d041bf837e09e46c38d0919ee39220dfcdbb1d220eb41d783b11bca34341348b35166606fc5f882fe837f06fc72483af07622ccc1d68b351a7e07fc17fc2b51c0507fe3a683ad0e8a0ebc1d883ab1b8239ec74b839b073212dc3958589167506fe1d883ad166a0eac59b874d0e8a0d741b2872d168106ce17f81bf1a2a001c0ff84550366369c3aa81dd0e86072c344867f046a08e414c924f1e4e2dc217fc1ff000e19fc3aa874308aa1a240d98da700221d2c0e581d304f209f472c8359078a06c457341bf8366369c0078035037e001c29a81ff01be01dc3cc887d28ba3cd20ffc2ff1a2a06cc6d3800f047207fa17fcee9084a3a2400385f50366369c007803d07be06cc6d3800f037e203c3cc84251d1200f403c41ff9e720b9c71c41b383fe3a2417f8007036607fc74483431d56383468a8e190f7a4a7c2108ecb0f8a3cd21a1c00703fe3a242108ecb03663cd417f881319d90bfe2128ee883ff180c01f81b3289506fe2ce859f00ae016432541bb89e250720d9c2711e6905c63b08728824b47ac25991e4822b213491640e3863e0ad435d86ff0eba1abc2a087dd112e229c4f082f116921b943928723007612f42f880e30fe238541a28343037605c4317826b0e7619b408a92810f41038e35786ff0eba0ad418f8541114e1c8c392854f0d76225c37285f10fba27845a484bd0a1e0bc401d810d150206cc451879b0fce0bfc6e48a530c1a06f409181bf024a1cec327866d0c5615dc07181ff05630cc415841ff840200ec61a8c49137a30fc341873f25a22e4423c8c430d2e156c434879f0229038e0ff81f922ea16ec0ae84550efe01cc04380e3153915de25e8561022a1e94311456b8f021a0a0d9c31f056a06ca2a0c7e30fda2a0a28fc56103ca2f2a281c5571151133e2ac8cb726d222a224bc1c5249d1146425883c87eb07949a14185830a0fd2224c0411d31111e5758724882707ec1df41fd8af607f42dc43ed8e4a4e4c7e742fd8896112493441cd86423e42002c3350781000e22a84cf0aee07347698577039a15b40018455099e15dc0e684510e7e125c223873d000a165c2dc81c30a960bf462a400388aa133c2bb81cd08a21cfc24b844707da000c0028597248e01442098c54892f) (q (ReplayFast.packedGroup 6 0x52683283d120e60bfc01e8faf029e052482983bf176109261249039005e0094015801d04f624e2124c3d5210a17a4017808b0c62102c3e9824904960ce4162828105fe00942ef8283205e08c4325808721962362205c3d5210a18c404583d7212a0f44839802f101a1e3c2058533213214e41ed84a5283e2baa29cc5fb213911d601b85fd18590bfe1eb83d105fe47341ea91c1005e007423a870913aa14cc8e985850b16273409084aa88eb11d44f182ff07a2279435791d488eb0f5c1e882ff239a0f548e085e9005e1aa44e88475229e0ccc19689b5058625cc89082b51a3a14cc23d91d3139a16142c3857b13ca242c76889da88eb0c6c37842ff85fe059c548802f004a00ac2f2801d08ea24e412e8f1288eb0bfc0b3895b136a02cc46c82a726ee277a17fca91076611d417f893d21a241944e7847505fe24f405988d885ff0f4c1ea82a9055623644ef883d08e6272417f80b106f2242a23acc2f1a3a0d7454883d507ae11d449e90d1016602e47ae9085212a2364485853913f911d615482ab11b2277c058847512162ad44ed4c2f805e0094015801d185e242c05c80b112720aa446c4c2f86722a446608f5d21a2098c6174cc182da0ce41ae89fd11b202cc617ca91005e009401585e5003a24e412f8f1293fb078c54889fd07aa0aa415780df21a2277c842909d211611bc31688bb13b61d846704a918bae00749228a65152233040e889cf936a432c4e7837706be2794617899099832a4453285d7003a491446c80af139e242c95e838313c92a4654888d91933175c00e8a9781664912548ca651efe00e41ea91950bae0074922826301be466413c91ab21d617ec316889d1176201405c842724ce242c8d3855b282d29962eb92cc87831df41e04a43a4be092a511c99d13991dee3bd937a93fb00e401f8f5c93530c7419189730792278a308c64725422272110c611044126761e883d71f7e47544ccd01f096a48424a9c98b1a42289a4a7c65b139120ae2a785610aa620aa48fc777152d129e28784a6922b119c32dc3d307aa196a482c1311a451e962348af882cf059c3d289b49063241449485b712011e963d2816903a21d0413d93468f4b175c00e9245066218ae04382428b4b32f4418892889ab0dfc9644391819a17a4017824d071a0a4c83882230585059e4da84d502ce16949cf862b0f4a0e440e847a583e217a417a802f05861e9495f938712a6253c2db893311430e2464c47a58b16160c0f888d90af2161c1568a47146e28b45088381270e07a437e8a6f14851e863d287a08c570cc446c939f123e3294486845b0a9e00ac00e88a1125218ac05d48a1a5f2246c1eb81f7249e4e1c1df873f124a0d7418f8f8b0a1e145496889148b4b059c4da84d511b2169419881af25c516962f4802f120207dc1938d650b4a4e6c3c8c2c50c95169648f82ad11f9064e0f8938682cf26d426a8cc11a2a4e6c46c8ca50326030450089950d26059c2db89fc8327329468a939b11b2153c0c9816783c2153c2f4802f0d260b140b3864b12ee261c4c5896f0eba1abc37f83710c7e1c944bd88af10c615c42bd897f0b4a2602325c1f7064e04bc532831482cf00bc1ea83d702ce05bc0b689a112de1534193812f1521064e652864b27360f541eb83a70326059c0b7816d134226b44ca854d0d261bdc39e89a907061d7435d92e5114e21b43289327134d192e1e983d70b2216542cb89f513da148c3594193a73607846528d1910ce22843498193024604a43c88d290d26288c1b880e31472192c4fe479187a60f5c4d689a9133a0c7c35d8b490a1e141a0c9c8a1074e1e440e087a70fd234b44d689a907064b2418f86bb1692064c4cc850f021a4c1a696c19514920c7c7724d19874e4e6c0f08ca50f66048c0948d1894471a4c094812325820d74691899d01c6288a691c3d307ae148c2834d199a5234641e983d726e205a46918a1c9a530f4c1eb8a271a4605a268cc3d307ae4ddc0b48d190e7e143453c899c9a471cfc2864d1d87aa0f5c4c8871113a934560c58cf78056007405d4cc1831600ac00e80bb165b42dc4da48c59302348450e44d589aa2362415c8c5136e23a226ac9b51056135251eca3d14721dac5214a3d8eca1d9c51b482b866220ac0f883bf07a20f5c0d484ea930b07c41ca92f2905702e40f892bf270e1a742f485d7257e07c444689b7005e0cc46b283bf071206a496682c707a20f5c64f8fad261620ac4a98557128520c667b8a3c89ab26d4015801d017634549b8939b192a20c44c284d5216e26b226ace0b10ba4a4468e8e6d09aa33024c2cc95111a07840b68a7906d2348c2aa84d5268a1e9c94887ed10ba2cb42d789850ece1974a0189869a470f541eb90b7146605a439e85449a3b0d740e84831911a07849cd89a3130242dc51e8831032a1e9c3f682b51c2932561e883d51929346622c845d13f53456015801d01764e6c4468901120a345434989249a2b42dc2db89289a1b240469089149a130f541eb8ae50a8a073c3a4829699ef15545194cefa58211da661c3d507ae34b2660c9a102ce2b9265fc77702d120c69cd8830997b32f42ad8561145132f648d8553123120c644688311236241448085530b6e24644928ae503864e1a418c55b0ac228a44d1898115ca16dc0e1938714711f563ea85630ac228323eac9110aba) (ReplayFast.packedGroup 6 0x36c1d581bf0ef6062429781f724b519ce0e1821908e623b43b9805b0a7a0f4c1eb82a90292120e9fa8bce8433278c0e188c50e06164c3b98339074a0f441ea842b0a9e162c10c876909061e9c9ae886c84330f541e8842b0b1600ac00e89b5043202ec0c8891e8387070c337c05b1399070e19c805b005617941e983d70aa219bc2c580b904be070c9848bce838714f40a48631220242641359216837f162c02d853d07a60f5c0df89850e8e2f3c0e1466f921615440f2853d13c619cc44f417393be28f402d8173141228a429e866f123207942af930d0ce721749488ada8cdf19bc15782ab11d202cc4a1417382e6276a2d3c47b1ebd05ce51e89e300b614f42d388d90f4a05cc328865313d2257445c855102ce24ac19090c510be19cc3744173947a169c46c89e300b60f4c1eb879b08ae1ecc0b9883d8d721aec64841738e06164c1d2853d10da29a442d891102e624fc1ca89b48f6728f42d388d90f36115c3818593074a278c29e85510b52216c42e886d252202c43e981e515b51e6e3d283a513c6016c29e89e9117224ac35d8a69016224322d3c1750e06164c1d289e300b614f40f4845d21f2216c3cd86b90b4e1eca3cdc79b13c51ece43686510ca620f44f4479b8b2621ac29e90f910ce216c0f483d307ae1e6c49c886d0d6e143409187b3017e030447e49398ca2194c47ec92b194a24923cdc53d21f2216c35d886d0ca6256c15781668ae7194432a896686ff00bc00e812080b7016c4f1421983ee1e6a02dc2190afa276c1bf82190ae614f401780250056007446c89d50b0a23d449c80b91216016c1ae873091eb23d414f895a91eb0aa40b3437f843215f41bf89da8afb1dd42be437f86fe08622c4c8830d050dfe3b385730a7a27542c4890b0aaa1e5c4da88bd127a0dfc9ad458987a20f5c08e858909d5227e3b38a708ae715cc66144e58eee2e7a10cc9e50432278c27286b913a120ae19385868ec30ddc19188028433086429e8263029214a44ed876113c623d444f88631056115405988d9202643e44a789de90571d8429e83d107ae05cc2d48e0b063226d42a7882b09d627b408e84130b0e0e1c41848f58a7a2d2418d8323063e26d44b985878bd200bc2c345d787aa0f5c43694110dfa27f22c3c64b26664fc210cc3d107ae08641c1838111fa04744aa42198432175c2c389b511ea0cc44da81f7005617940b3825d27e2493c39e8cf7010e207c9808a9091eb00ac2f2816704ba13743bd45d78bae007492283d107ae138c27589ed10eb054412142198bd2175c4ab801d248a00bc1e883d507ae0ecc10c88750a9e13ac4f6811d197a0e8438882c5059121d629e88f5053a25945d08968843306444ab887511ea0aa410c48f58a7a17a42eb85e50bbe251c5d08fd490eb00ac2f283d107aa0f5c2a784eb023a32f4388825f1a11086629e821910ea0c8c18e88f5130e03343a642198ec614f451c88ed118a0c8c066884b0e9a2d2410e8219130127b61e883d709c6054c275495787a20f5c294857b09c5252e1ea83d710da504437e89570e22258a29dc5e90bae17942ef8fd50a76252a4bbc087262d139629084e4918b0f4c1eb86b90d7623124b0c5950b26286a3d2c3d307aa1e92495c3d307ae25dc69089ec8a7724ac1d4865310e21ae435d853a92ab161c27549538e2226b221cc7670a7a0f4c1eb86e708721aec4a9492587a60f5c4aa8d2112c11f4e1e983d70d721aec686477b8a7a05243188f128a7b143c272853c8cdf4afc4da453d924a143c29e866f0ef6276a337c7d30cde2742492c9d10a2227343e9c3d70a1e423429ec53d084e1a1229ec7d30a7a339c6af89d11426277c4d488d9049628bc152895b066e109c87d8a43124928be1e983d508aa115c57c89c8942714f44ed492587a60f5c8aa84f122b919be4f18513139914f653287d313a2153c2878ab5124a15b485c85810af628bc4da8a49142605bc0f1853d06fa19ba55ac7d313a2144c2bd89cc8907246c24189a2952317a40178bc9073d299621390a494870c744b943dd90860f72511c3a30752059c4b24a1987a60f5422a845708ba272457c88d893fb28a438889a2939f194432989f5194a25924d4c2af054e059c4da869312d121ae15782a710d524962c1892490d7059c4b0483d994a257a3e9c50f09c91e3e32989fa8d531bf43b1872489cb0f4c1eb86b283870bfc0a783d107ae070c64d84b1098e47320e1c3d107aa0f5c80084e52016405c80d8533095a070a189c6c7062518c60a482630bae0074922440b82f60d4a0a4c1491932102a274d459270a33d2205c14905fe08d411c893d11b229949f889cf22864fc44d489b484930d7412441c387aa0f5c5048cc315ca26dc2a28a1903861cf42dd87d4877f0bac174901e84971a4c4da4149877e052427483d107ae102c17f824b029e288a274c3bf029213a400e802f0242288a274c2ff07a20f5c274814f049717a401783d107aa092c17282cb226647e48ea82c510d60ce41a4880514864412125c5e9005e0f441ea8631229e0b1443583390692201492f824a8c63444c16c91708497456412590e0877f05241e883bf21a2460229cd2790a89102e2c384e2877f052416e82e921a20bfc1e8914f029e4002124c3b527e226d20a4c24902920f5484283d120e642742fd862d07be202494f8f0b0c8d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7438885910aba06d44f8885f10b6217443186fd107e226c42488911c6a1c941ae81c312561ae423d84fd036e4cc20e1c75d0a7a0e9c35d86e310e224bc336831b064227ec34b89b4837f06fc23289c8837f241433781890112278c1eb89e504c21ab48ff418980b627340df81f10312092402d8089038616320dfc33b031209240df845500b602241e983d507ae47a421783710b1a1c444d189950cb62be4163437193c627943ae83d306760f5c8f481bf085e3c44124845501120f544828d1d1392242c4e8844b0d72193c52f418980b61a74124837f06e20f5c0c4921286e3022402d83d507ae16943ea8952831311540c481bf06e210bc1bf853d095a328402d83d307aa0f5c29785bd13910dfe04483d7120a0cec4f28d1d21b2274219dc33b13c50dc61e983d706e2131425991e686e30f4c1eb91e9095a47b2124cc9500b61a740c4837106fe04341eb853d24220f441fa8f9702b215dc1eb81af049246921fac3d307ae47a402c92150bf6037c459437f87ae0dc40d5901886e315e42c18189037e12d41fa837f08f60dc21fac3d3085e06ac8044189831232542bc805b0d3a0f441eb91d1031232541ea845507a646fc1bf847b0b060dc61b8891513910dc602d89c908aa0f4c1ea83d70f4a16f4472837114390dfe22a805b07a60f541eb89f10b061e9448a85bd145223a41b8c45d144106260df845513c60f441e983d507ae06241b8837f07ea1ab449490750ab2473c8de847b085e289c2de8a0087eb0f441eb91d723a214cc48c856320e90dfe04489e307a226b44d086ad0aae475a1b8c08913c60f441e983d507ae1c4431e89ad132a1ab48df418993c60f441eb8189067647420c4c45500b602241e883d307aa0f5c0c491bf03e21634388899513461e9448a82c791a211744d341f181120b1a0c4c05b0112278c1ea83d70d5a26b43888a330b1a11ec0c441bf80b60f441ea81bf0d3a47120dfc3d5068e07c41eb91f7095a06fc25a900d035a465c29e91f902a609248ad434780b61a720f8c9e303e20cee35689e483e307c402d808907aa0f5c8fb84ad037e1634163c90504c3274423d8d1c83e302240e1c5311a3906fe1e883d507ae470c8fa84b323f506d63b385a882e714f41ea91f323f616cc8fc40e38bd200bc1618cd28113038c0f9808881c7070c4f1805b01c6244435685e902e60ce401783d1003a0f5c09082c506d620c4981864b073902260e180e302e60ce44f1805b0bd200bc044891b12220dc44da82c50c9620c2044c1c300b602244db81b5141a28a42ab81be836b02244db81c313c6016c0da8a090aa60d1c2db897a836b26dc4f181c30bd20ce4017802b0bca0f441eb86ad0aba0dc4985834702ce0b1c1309135220e0cec0d491b28113016c4e6854f0af206d44f181c307a60f5c0df80890d6e2f12044c37102ce15e42a7808903e2258c32a865313e22454516408986e226d42c886ad0eba1bfc1d2853d07a60f541eb887110de21b404488631136229c2d4892f0e4a1c8422a831b06ba0dbc33b85bd0b561e0405880b90b9907c61b889b502ce1ab42a7875d0dfe14f41e983d507ae193c0f8837f0b7a114c22a81d50b52143442f885d0e7e226c448892f0e4a0c6c1ae85aa86ff15cc3c7895c83e305d41b889b503e2153c37f891506fe0d749d6437f8f021ab43ae853d14de1c940f488ad115e226c43187f7125e16a429f831b08622e7c46e43718dfe07ac62b41bf8386278c1a385b7130106d61a381c313c614f40da81bf143a231451489810433169c2288502837f070c4f18347036a0dc42db897c836b25844f181c30eba1bfc1d2805b0a7a06fc5068a09140a25ec1fa817513d206d43ff88710caa257c0b3836504310d1e4f181c30eba1bfc1d2805b0a7a0f4c1eb8d2112c20dfc0df8a0d141228140ba83f513d206d43f987ff10e219544af816706ca200c1a3831b048a05aa0dac86310821fdc2d685a90a7e06d421784fe87eb14f465287a5122a257c4708a1121f2194c963437f87a60f5c690896113c6070c3ae86ff074a0f54356837f143a2314514850308f61fdc8fb91e910e210dc4e789f5122a28da1bfc1c313c61ab41e983d71a420bd43ae86ff06e2286c0ba837f06de29bc39281eb114e059c3f6938f12490dfe02d853d0a5e05221b8c9610386278c1b588b90d721ab43ae86ff14de1c940f481eb114e23a40b394110f4a258c32a89f084330c8440141c382e627920c4c905144d038e0b989e500b6038c2b189cc81c70dc44f1875d0dfe05cc19c805b0a7a17a40178189037e1a74162872501c622b44bd889b0dce0c8c32589b4831305cc37f89e306e21ab48a6853d0a3e062c19c802507a2177c1eb818926060e741cf83b302ce0cc42c392f904622fbc4b2418980b6062c1bf41738e12016c0b98189267a11bc0e188e11422327c1578b2c838705cc0c489d50386278c10c846f0ab224143818593074a277c4e887650ca21ae452d88a8843305cc0f9890a838727240c4846502e506260c48172837f278c02d83d307ae20f20c4c3d107aa1604215417393c614f40b98773031228a40df814900b60f4c1eb8482837f1d9c29e83d107aa06fc4748473016210ac48c854f02da0db41fa41bf8552059c14f8962831305cc19c805b005e009401585e5122a070c506821908e619cc0b389b504c2) (ReplayFast.packedGroup 6 0x8341058293038e05d43a481cf0b76143c2a5874f1596043c107835b004624244b886bf13a6272c4c785a70ab21144454402392b250141058acf041a0a4c0e3810f02ea1d240e7802303aa17ac016854b09420bfc501891303c22564105820d250e287c45f820f0526073ca02874906b6266c56789eb1f2a00a400d80bb04c60eec51282af219e26e20bac9591f2a50141058acf041a4a1c14981c70e9e2b2c087820f039e1d241ad81d50e8217ac0168023041200a400d854f058e143c2d992eb0ada128417f832f067602ec131827f06ba05d45018a25133622fc4898345143d05d64ac9405041608349438293038e1d3c565810f041e073c3a4835b0c9e05d44cf8321120505d6131859712b25014105820d250e0a4c05e81c70e9e2b2c087864f074a05d44938a45131228c40f0816d06021afc09487030cf64a920bac3a50b2e2564a02874f159608341058293017a193c94386ff0432281c507890f12f205d43af81e1163908664ac94050e9e2b2c105820d250e0864460891714560d160f083ba843322a410c8175109e23fc3d793fe867723dc46688cf11ce237c10c88e2865f27fc4ba89e713d6264c10c89ee864325b44cb89a513560e9c35f875f14bd0c060f08301142e133c518430182da0e940f085970dfe1d7c39388af114e20a40e0886d09f61e0a10cc6bf04310bfe3a78f8e858f109c324410f8e82043a152c265212d098681d906a8497156c3544249841e08341c5840a83e30d1418041c3803a021c74741bf86ae0d4c31b8a3e836f3214582855b18f106d630685f70c49049601e8124829300f407a81258f1a0f82071cfbf0956129c4cc402f8ab2158c2af8cd08057233446988f7119e50344714025803a075406980d702c61c8c0af401d803a009401582ab049500760da812501c617a401783d707aa1c4416285310a9e009400e802b0a7a274468e856d13b628643e0885f0fce110c917897281c714f40a4802b0a5a276c29e8149005614ac0da80e3004a27444ea89cd08f6286400e802b07ae0cdc8ae41b5907200aa092d0d501c714f40a4802b0a5a276c012866b024a11dc65288cb01c504960718455003a14f475e80b301623dea012c1b5005600942ef89df024a08c44ad833726ee26d4120808705462362092c12513bd06d64ef802b065e1b1c04441898d7e169a0b9c2b510f5059e2af8ada824b3104015401d824a0c6c015853d010e0bfc29581f527a626d4017801d1486435c0588120824b00ac36988d901c60ecc4d490cb1882277a071c24b005502263bc86ec80b70e242d5402b82e6038c0c4890b00b600ac4ef405b824a016c49e88bd072226d4152895a80b714f44f1816713b6022468e889f10ba4a440f2805b139a15640b784d48057059c02d802b0bca0f4c1eb8473016606d43a7865d179e09743bd41b58d0e04920c4c089132105ce05880e382ce016c29e83d307ae05cc0c481490a5e348409280890172038c499418991ea23620b9c90b02ce016c29e802b003a05cc297814904c602ea0b9c02b003a02ec0b9854f07a60f5c098850d0e8e1cfc0928169136a1cb40b381250112278c29e838d0f2e268a0b9c3d307ae04c428687470e7e1cac0924167824a0224015801d267a26440f98e0f017504964f2816713c614f40c4866f0d5a05cc2ab812510c105ce092866f13c61ab43ae81b5036e165c04483d307aa0f5c4d18a23118a1c445148e3523de229c2eb843723f90496092866f0aae059a092c1bf02ce1bf4092416781123472092c1670a7a062433789e30d5a07c40b981b7024a10dc3ae85970e4a229c0e1886c83e33ca479b85b31ded070e337818900b6278c29e802f07a200741eb81f302421f4c4ce930b022616cc80a41258a7a0f441e983d7024a47b42d991e282cf19bc4f186ad0eba06d40db8597011214f41ea83d71346288c462871114521bf439288ad114e226c2eb892f0caa25941918166837f19bc4f186ad03e206fc1ae81c306ee26d20e1c1b507ae278c4628a230eba06dc2cb866f00b614f41e983b303ee059c4b286550bae225c497831b07861cfc5e741bf86ba0ddc96089b4836b14f44f181890cde06fc2ae81b510ce200442f889b068e02242f4802f07aa0f5c3b089b503860b0c124896f0e2225fc9f988a11201092635d831f125d070e29e89e3031219bc0df855d036a219c4008761136a17a401783d507ae070c3888790838714f44f181890cde06fc2ae81b510ce20043b089b502ce2174448886310b60d1c3b381b70b2e070c39a87370e721bf44a5832726ee161c51682a11285070e19381f70e4a0d741c083c30f0220ac29d41bf868e1684337818900b602244f1853d07a60f541eb89ad0e2228cc2a881b510be226c21c831f0646262c4da8d2103a2289c1c4847b0b1a484a0dbc66f13c606dc3568249140106de0df81b7194a070c4b287a5122a23b41538a36838706dc33781890112278c29e8767049215740e181b510ba224471a8d1c849332944b587a5122a23e41538a468387022468e853d13c60624337855d036a2174448885f11361d9c0db81bf0dfa1c941ae81f1038619ba0f8c53d029218c413a909e8387278c02d853d07a60f541eb8bcf0a5e1adc39f874f1a4224bc229897306360c840e383c3136906de0df866f031202244f1853d07aa0f5c500899513ea)) (q (ReplayFast.packedGroup 6 0x3ce0798e1f05ae36e22c3c4ed11e6138a2c1c59d0b3614cc33a457980ae01642e445778be617dc6dc45739cfe2f5c70244f38e9e500a06bc0d301ae0f4a09ac4f3026a141a29ec7950e2102f646b80bd26ee14f22afc20f04160cac988424985de3f2205ec8d70abe008c12482a7017a260a2afc55f0036008c12482a7053e29044a48393070e29142db89a48abf1a4c12445598412082c11f453f8916141a29ec023054626c229dc36702b901b60368d6a8137026c31c825c8a6341b416d90408a0b035c018450383d229ba087c6ff021d13fe8b3916889fb016406f8859178513ee13890d089e714145f586c90585121e07a848689ab1d0c3a0821d07e2077c914812f06ce371c11844cfa7d612d6211871089571d3c3a086ec843305f405b8218894f0c8c5319412803b007450541ff803a07fa250c01d15e5120e00e881c889300742244465803a1c320c2c01d0309115e00e90ec82ef00740bb4453803a1b020bcc01d02f1114600e9378887b00745df443b803a3a3a21cc01d0f9d10de00e8f308863007432f440b803a24821fac01d27d10f5e00e8e8487ab00749c843d3803a302a1e8c01d0f990f0e00e92dc8777007456e43a9803a4f2204fc01d013d0e4600e89c486ff00749894371803a22d21b7c01d25650db600e8704826700740994367803a48fa1b2c01d248100c600e803086c300742f641f18ffa1fe43f387ed03e1069e7a381a686af00741d88dc711922fea1a3c57b10590d162fd88b2867f1cfc32442478baa091a125c37d0495059e0f28166867b0e349d2433b86ba2fd219cc0d50cc104de2f58136864f19743a64313864e207a03ec12d00f9000e0018d4c8623000c73b430180063bb217dc0031dcd0be60018e2c858f000c6cb42ab80063bca14ec0031d7d0a6e0018efa851f000c7704287803a0a040119320850b0c7c3d542478bba2c5210cc57118c504de36581368383083c5784175874e304a014c7671ce9006e10682090052008c0ba801b048e0b1a00dc01b017208640e088c68493008c12482a3054e26fa124d0bf004505d6107820d02ea41c40118219119e3adc14f8930843302c400d4029803602c40144123819e49a2014c01b02ea4afc014835f0052083c106817520e2008c15188ce8053006c107820d02ea41c44c68367017224d200dceb70052006c05d8123267a05d2091ceb702460864133826505f508660118123050a083c106817520e208241058931128a16440e088c7257a24d414d876f051e0cfc043823b06560cdc496873b1299070601182a303a224d2091c175273a0864104820d024609fc4a2412384320a74059821904920a742c8820f041a05d4838802307520824105893511f60a6c0f5876f02da42ac86d8287024607043ff83b70636021c11d4123841e082c09182f9125a0cac188429d80463adc189893484930864107820d02ea41c475b89308433083c106817520e2092414e821913190a76107820d02ea41c4011829d053e233a124c20d041209241b682c6853b4af40ba42498492008c14e82a112390a7601192b7053a241a124c2630052006c05d4219853a008a0bac20d04320924104820b02ea08641248209041a0aac163d09720690aae141802284330aac124826303a2083c106837b070a086420589068557092401181d1053a271a124c1d1041e08341248eb712a20b1c155837d06a605ec47d42c786020b1a189c2a3118d0bee01182090416083417d42c78046082c10682c686030a3c01182090416083416c82fba06a0a0c81442498492368c19b82fa85ff0cb418942fb83a2271c011820b041a270c35782c7a1860a0c879428f8046083c105820d21b60a0c857424983a224d414781d1126a271c1248383120d0aae1638934851f02e46e84175a15640a413590c0821f05b431f40bd841e082c59b402392b2082c106828f004500ae098865880472564087802300560cec23b402b92b20cf40158f9505fe0d1422c833b11dd00ae19e895902ea083c105820d1f2a501494382930e9e193c3a0874911de02f40e781d515960d6c0b4876b11a600ac15588c68057234c0f588cf119a164418082fb068e23dc015831d167a3af42a9855d0a1e0ce21a3c1eb074e0e5c461831d056a05b42e78b3d1826143c2af855511c60ce646f8b9111cd0bee1d3820f0416083488c90e905f642ea180c0b9060105d64ac817513623be4a024175867a25641a382af06720ecc104820d068a0cec1ab835d04fe05d21abc0c103d2082c106940505261d3c3278749039e0754565898306ae0c6c6d143578ede0e8c4018b3d1d7a1ffc2a7850f105210f421d83eb0802142c2a58a1f14561afc09484f2868f2564157820f04160834a02928705261d2484389a4868b043c105820d250e27e219ec02312b20cec51a8f95280a23ac3a082af02d226ea17dc33d067e0be417d92a48677082c1069286865f145c79d4321a2160e6217fc02312b2043c19082ff11d50c860118959021e117422d89f28603234c467836311850bfe22b88da858f0d94498429b853623ec1b1893085370d841bc8902843324d44e3836f131905d64a489bf06c22692087c0d90cce0a6a011c1f312b25014106820b0526071c0e787490e822b3c2f5802d0052179c0878023082e15b42a485bb0a464bc2011c9591f2a235c4ac94050e82) (ReplayFast.packedGroup 6 0x13c43c343cb8b32166c0db83cb0aaa154c58544338b3616740798ddd0b4a35521e6c51518ed0c9e3478691064e366a1e2c62d0c5e364c6148d7886e736e4003854f0eaa1d2c3a185990b36167c2128d990e561a046d994090e3219dc0588e5a864f2f5c6be426b951609ac19383c5000e0dcc2cc859f08ee0f1e075823e86e7153c2cc859f085630a41e394090cfe02cc0588b8f06e636cc1328df6878f39e46cc8d9521a10f16003854f0e961d0c2cc859b1516109439583951b323bd413886790e322e7466c8cd5017215545974395884a10840ee85990396167ca04867f01de02cc0588e0d171e0dcc76b826d1d690dce3a1874b0a9e1cac2cc859b04e21c6470b854f0e961d0c3958db30cf21c645974327800e15dc6dc83271d362a2c2cc859f084a3bf47a5940914a209c405980b1171d0c9e01484a5191e203c3e18d0304e23d2a158cea71af509ae11c8dd303ba1d5414c82b1064e015c014854f000e12943a587430e561a0c13580dd06e617c4953867919121c6474d43739e963a542f992a684d71d0c3aa8239001e077414c82b1064e00d41358683078909ae3aa87430d1207740e580ef0a9e16642cf842b18521b5431494091dfa39e477a8de90e3209aa193c0110052153c2758bd7001e349416d8cf88563001c545854f0e9607743a185990396167c21280ef0e56502477e8ef50e3219e456a83310f3909ae13488ba831307640e58162805300a42a7874b0e861caa014c02904d6062458b426b8b32166c017826b0aa2155c595426b8b3616640178b250aba2c7a0c4c0290b32166c0c48b11162506262cc859b0ac2156c6554029805209ac76d81890a9e1d543a587430e563b5c00386830e3219e465c426b80521734193826b0a9e02dc19382630daa174c92287430e961cac20e8189016236cc6cc8db90e32175c158426b85de10cc1358f4a856302c419383730b32177a014c02906e60ac40148189080202c41938373072a36e42dc85bd0e3236ca1cac18901620c9c3aa859b072a14cc55c82ad055232b42b58c32872b153c1b992cd000e14d42f787430e961cac6e68189079a173405883271e2e3c3c73f87190c5a49ec50a8ac1100e20343da92550d4e0ab431042b18b3a166c24d83c70b5506262e684af0f7d00a605883270b32166c23d80290aba155c56485370552310a014c5cd08f612f425884ad01620c9c1b981d90b3200a42f28189056231320c4c35d03b216642ce87510b360e3c1ca8bf7188630fc17182d70f8e1fc441f81890b9e2f622f2c4bd096207642cc859d0ea2166c1548ad1158a0e3c1718a8d163629fc2e7c32b062a377471840298b9a11ec25e80b106e60d742cc859b0b3e15440148acd072a0b8c54c8c591d7900a62a8832706e6166c2cf8029193a0e541548c2a80530c9c22c82a90aa2173425884c90b3a166c1718537187a00a462283371c8d14de25681d9056312bc158447b81620c9c1b985cf0b7a173c2e681cb01620c9c1b985990b3a14dc2ef85e50bce0e545608ca90bae0bbc17181e90fea4e1c23d45e78b3a167c6188c27152a0bbc17182d703d2030422c81750fea2f5461c832d1c8d17961ae82e305ae200c3fc87ed0f8e0aa4560838f1511177e55d8cb5072a17922e7c5cd016202dc052832706e616642cd85cf157632ac17185330bbe17961548c348bbf16742cc8ca70b3632ac1c48c0910362fa419281370c3238c22e7c7150b9a072c05883270b36154c2eb8ac715720bbc17181e90fea11ec15493871865173625684348b7b166c55c8cb1072a0aa4619447b8b32166c23d44af895a12bc26484b1098e3c5c62f8e9a895f35c425784c51aaa317c6a1447b996632bc2a98cba878b16642cf8476864f0c9c23d8557078a153c3a587430b3202e43958b98895b06a41b9447b878a16642cd80b917190f16193855106e60f141cb859b16d90f1619385510aba166c05c8b92864f166c1938c64870307ac28a86b9094d0c9e1c0832701722e12193c59906e60e041e2835d03ba16741c78397072a2d3c5bd8b5b0e0607ac3b785bd168e02c453082af05462e041938b3a878b2dfc1cb8cb48703154c2cc8c6686e7166c05c85cf08f60dcc1c08b850aa62df21c0c55d0aa22e4a1b9c1d30a9e072c0d885cf0bca11ec25683810aba15443a181cb0b360dcc1e28c468703074c2a781cb0362173c2f2847b095a1d0c1c0855306e60f1461d43818b360e0465844ad9bc2166c7298e51084a10747258e4f095a14cc632447b8bca02e42cc859b0bce11ec2ef8e51084a107472585cd1c9d11ee2cc859d0b362e1c5c6847b16fd177e2e785e70702177a2f3c5e50b9e153c0e581d30362378405c85991ca63b742f48425083a39fc72e871f196a131478b45e58b9e153c0e581d30362378405c80b10b32175c2f28e530bd2179c5bf8381196917a62cc859b171a0e0466845e78b32155c64245e58b9e02c42eb859918ce175c2ef85990b36167c2ab8c588bbf16642ce859b1992334423d8cb48baf167c2eb85510aa6324c22c8ac08baf166c2cf85d708b227da2ebcab90aba2b322e7c54f0e961d0c39745cd8a6612b465545bd8d7e0c7415a8a81076d16e66c985331b3516ce6d08de71a5516b602b85c88b5737845eb85b88b530b646c045a79c360b6c7a545a59e2e0bbc6cd40f381e635c469582d91a69))) (q (q (ReplayFast.packedGroup 6 0x39a207bc1ab0d1e003c07982eb05da34ac0d68d8b0bfe12cc0038189029e1b646788e691b66202c38d8bec8067337c347800d0b1e352c019805925b612141f7851b00ea1b5c07b80f9018211640f492bb0b5d06ae007808b1b363c5c1758e52811700340d984791baa10ca007c073001e022c5eb8e1e8117003c0398e1f01e608e43a581d301160d64007800d036610a4003853501e6004478b8dfb1a4a3a6c98283cf0f4608cc7a588051bb2492460a8b790d1a0bd41604013951e1e8a007c00f05da022c6f182050025022e02580f30eaa077413c92450ba608cc14c88788027166c2ce80110356377400782ed1cc6394c25b80f50d1e0f3c00385f30a6a080460a87b7100a081c68080350af21e8c0098e4b011610847274207847203ca100c62f1cc506ae0398e0105da34d2079c0291c8e03cc71182eb05da081a079c029035603cc9668d8081e700a472380070be614d42cd859d00e637fc6ee8e310d1e0f3c00681b3040206b471384b30846390c64780f31c5506b60068429036506ae0148e4700e637fc00681b30422360430382ef07ce34e407f81ad0355084672185d3000e14d42cd859d1bba38c434783cf001e1814713927b100a30546ef827706924a34013825e81e7331c402407380e60b5416982d101e5081e0078d8081e735c40088db880e701cc16d8e6700e60884039810d056603cc11c8073000e0b6c1598d25259a14d42f786050b4e3ab474d4073886a00a400880730b52391a039c2b300e60b6400385351e9609c40a784191c324ea4a2e4073801a06cc0088dd5040e366c34a8189002236e4003857700e5062601485b280e700340d98dd51b360f3c29a86d90c4a21cc028c869078a36ca014c029000e003c17382df00a2374c24e8e6704fa014c74d8d7b101e1e6411a85a51a490146014800f05ce0b7c733827d06361d0c0ec821d00221d540ee81cb249e0a644bb868300fd00ce6cd84f11a9500a600681b300e608446ea826b01fe06246cd8db91a960b846c281ad005213740a8812119e200cc02880591b1601e425993ec8053084400681b3031236e40398d4b1baa366c18d87430b3a1d4401486ef09e21b7463a4189842209ac07f800d03663754039831b05ca0b7478b89d71cce06b4165802909e2062425284e11d36180c01f83e11016211428e85cb000d06260ec81cb03110b2e00681b309ba507a135c4af0962387a039c073042308446dc82e71a55084617182e51ae101ce18d87510e861bb400681b30f1601cc01441ab89c204820c4c1210086058a039c31b0ea2076410e8317095e00340d98dd50396001c370818905ca3c5c70f81ab01fe48941618163094a2b0c2ee8e9b14fa2eb40398eba8313001c370800d0366375418d875103b2087418b81cb1b3636e46be84a9035603fc91282c302c62b0c2ee8d8b14fa2eb46c78073880e4b6a014cf2d05ca3682006c00d04220b8c1088189001a01cc014854f0b3a166c21a82e50596349417b8e1e84230624006807304d633f47238211086a0dcc16c8dfe86e700a42a7859d0b360bde6ee815109c50846014826b0312153c08682f709d62f5c6ff4189801a08440c4826b1c8e001c3aa8743084a38bc34083948313062421a82e3001906260c48e0d001a1d4413587430dda00a426f8ccb000e172c1b982e505ba12b40d48e6686e709ac0ee81d90396074c7148e310d8610842c18e2a831309ac006807319fa0b94692400d84d607640e581890022056c0c4800f001a09ac1b98e2705ce3a6a1b9c26b0a9e1d543a581dd0e86072c11a84250d021cac92782990795062600683731b1500360038029094a17d4006803d001e0f6c4498188801b001c2fa8029094a0f84405888b001a06261358d81000e00a425287430b321d442cd86ed1b721b6c1938c7d1906154c919400d800e00a41ec80730a9e00440078189001a13ac17b8bd7046a33e20c4c00f0022001c2fa8029094a0f841ec826b0a9e13ac5eb92ff1c1a0bdc0c48dfe85ef09ac110c2cd05b6391a0c4c80724aa201492485350c4a1b6c70f8ebb05ee0882039c587086a001c1358029094a01cc26f81891c4e1e8c01c93ef101e33ec66e41898052161c21a807309be003c003853503121b6c17288231b1506262c38435005201cc26f8007094a3a6c3d1803927de203c67d89d680e701cc0c445a5806a01e43c285ac8b0f072c0ec807304d604340ad45378a6e00f401c8cea8a6f350c01a8d0689630b946be44af859e0b2c6dc43cb879602c4854418984d6062224dc5c9000d09ae24d80290a9e1d2c0ec874304d6053c47884ae8833349416c8cf884d709ac108849b0052153c2c3426b8962126c13580290a9e14dc11984190b0f139c23c84328833126c6d0826b043a352c66584188a6f126c014854f1b16004427644b18052129413583d90a9e126c2c382331b4236e42ff83db1016222c34680070db238846d944179be6105a24dc0290a9e1d543a587430b32166c2cf849b09a2108421286810e560f2c05894091dfa3b747608e3d1de912b62a7874b0e8612ba24dc49b1a9e09ac014854f021a13ac5eb84ad1c3e0bbc1198d7c895f1cac1e544ad800e00a425285f507b6201c92a853505b651747a5449b84d63a6c24d82331b15126e1778d4e8833366c27885990b3a166c6378c710b72168c20c8d9888f7) (ReplayFast.packedGroup 6 0x95c041907f1f6a00d40144459880e2e6c342806104c601fc11f8333064a0644a16842f04ce09cc81e8f61212241fc04d80df2112112c945442f880e098c8348f5b20d6418482e80df04d21f4481a8813085d111e1338273207910d614183e2870b0e1461244338bea35fa217c09b20bd107e192942c853f015c30680390bea0a7a20cc46707ed101e0e8826f04e246d4203841901d63e1401b85f701ba3c9c335846d047e45a449d9190883307447b2440783a20fbe3428f26853f3c0c311829f10b1095e183942c80c3090c1318061047a01040318256854b0b9c8364257947e02442ed825704b101860308261054a0186137826704e6018481e40af815e08c2030c2630122096451f85db07de09bc13980610826021c11d84190092101a20cc26304ae032c0fa80ef07ff11cc7934257803600c4118817f056e06fa030c26314ce024451f825907fe09cc1378daf07de4fc420c8bfb008205ec0df81ed04c609640bd83b50036018412b803101fe02ac0d8829f0b163ac220cc2630122096451f85db04e609bc6d783ef003608ec20c841f01760d9c0bd92f704060f5220fc0150092435c118441984c60244139826f1b5e07140e380f3080f0b7c7da43ffa80618ac1e08a6a87df0fbc137827320ad05de0bb805087e703fc01843efa09e09c48a443eb82de1bf422343e780be3d3a1e8c36d0e55095e15b825700610f3e232854487970b8c1739092878b2a9c1518c1a87530d942834395908a14621bec2ef1fe50dce17791ac86df29b45494183830600c21abcaed05de0b5c8994345a01e422c16b912a86532dcc5b5851516dd0c9e2b0855316050bde0c182f582fe00c2169c57f1c150b2e0e3937c85630c941204275865a05aa135c1f5019a0142110c7a10a623e92108c7750ade16ea103c7750b0216ea102c1f90262292a101c06b00ce0142084c1090d42349a100c60d151d077e0c4819900a10776363832883b303b407b406d851a18d2003c00700d9074e003869a8397001c1ab41bb800e2c320dcc0070d3106ce0038c5a803b001c00e4157800e055a04bc007012d05e60038178835b001c24c41ab800e3f320c4c0071b8503ee003927c81f3001c98e40f7800e0f4207ac00707510186003806081e7001c8b540af800e1852054c00706dd0276003927e8117001c9374079800e1a2a03ac00701f501ce003875880a3001c0ef403b82da1bfc2234033800e02a404e8367015e07b41d880cd03be316c0bb822508f900a621780591066118a009c37d1679004602c8344801f05bc59a400d84f2014a003c007035a004c00880730b3a166c0068e1f1bba4c12006c013002210d403984b7099615ca003c0070eaa00343a186810a6a03cc0098011086a07742cc81cb0b3e003c11c805301de502477a82b11cf1003e007827d002703cc01481530052003c1ae8433002600cc6dc8d2b00761b4c003857700a23664006c00d084e06ca028c53501ea12dc66f832700ea362c6bd88051016201c41a888b24aa121c24286b50c3e13dc0284075801a06cc2cf84db083e31542178d9280a31d7c37e800d0b1e19c433b81b8807710cc0198d2b1b7212dc00983eb0052022c079800d036616643a88bcf09b6056429b8d8b19e217fc02c83e1101e1e6403a800d0366037c2138d98806700cc17784348067004c1f58029011603cc00681b30b321d446b8803b0066136c0038577179e1b4c0ac92ef00f100ce6b8803b002600a404580f300664c143018159040201e2009c029011616742cf805101ee0ffc7068dd3000e10d403c85350aee0bbc01d80f900664c1400940f9801a06cc2ce859f01f1014621983cf005200340d9859d0b3e36e41938d8f1a9634ac70684b7000e33c42bb8051100a1e8c6c580f999c6136c2e88d0a80a314d4101805081ef351c1778eba80f334941778cea80673a6c1778d42805303e407b808b001a06cc0ec81cb02ba06ac25284e100f200a46dc8d9b1b1633c42ff803907c22014407880b24ca20d43cc884508f600ca014c1d90396057400681b309c212940148d071cfe00dc0c492db19f6211a0c4c1d31d3500a60ec81cb02ba1294086800f06ba01cc014803f0c060f84402880b24ca21140c48f1705e6349427881bb25b61f7c02c851b0ece22641f9860f0dc906262528603007e0f8440588450312343c0e992da831312940c442018dea0f8203cc1d9039603dc0ae800d036606ac27084a501f2080403c8e9b1a4a4fbc4eb407983b2072c0ae800d036613841038d0709ea01e43cc887d0409081e30084a5007e0f844039255040e4fbc24d420799ca081600386d9036908060ec81cb01ee057400681b30356138407c8db91b1633c46a580391cd2015ca1b41d38db2001a0d5c0f90e8616642ce87510dd6303a07cc0f700e600340d98e131b4203e46ad80ff283e344400681b3094a138474181ab27de2c620d5c00d0366138474184a51a22062601b86f5271903de079814f086a1d543a180f708aa1a242cc859f010e502207bc5990b3e2a2c043847701ed03e679682ef1b4103de77e82ef1b31003e00780f71b72399c17480731c3e35c407f800d0366507c25284e11d3633fc13a8f4a81ef03dc07c4079806e015c03c40f980e638040078d8505de34f407f80f3001a06cc0038535283e054c270814f1cae392c68086d91c76)) (q (ReplayFast.packedGroup 6 0x3e2a035c05926ee01aa05bc5b7190501ae02c882f047e00a413183a1073601dc0148263016e0e8202cc26301e6016410081d900d6099c0c982410322089414b82cb04c6064414b80d10502008c1ea4201808a08d414a807b2489076602c80f304c601ac4468267048208940ec9387038e12ac14b41d9a5f2098c3558281004600a40c88297039e071c0ea80d1249e1cfc39e8777073e0d6c3ca91690596058c1e98bce82934d1c3a08b9e80d7098c02c814900d64d1c778414984c603cc02c823302920a5202cc37d04c600a407980590712080202cc0f304c60e3c0ec824100b2033482341d984c603cc1be838f046a0894823828d05160a0401183b124d607640258dc708750e3e198837d9de203cc0148263019a0ab41be839903ea012c183437d871e080610092cc80b3011411a805924890ab601482630e1d0a7e2128e9c84cf08cc19981910529099636786cb06c103ce14080230052098c0798265053e08f412192f9044e099c15643078502008c1d88255069e0d9c02842ad8082067c0b481f709a90a7e1988264817702ec35780e884e706142a5426781b20a2c23b94091b2909961318b4301e7021c07982618662090a100c5d30e01072e3b28767190103ce079824304c6052619b819081e700a49a38dc70502008c131803307320d3c05681da80ef0a04011828b04aa01da076c10b050d02ee55782ad190d01861a7839880b301ec14c405597a60c7c61140298052098c10d85d300f6015451f8059208a018405d80ed053e074453a86db237209a487940ed84ce09cc75740bba8060f0403f406180b2015420993831e4d016613180290436174c02a8a3f00a608cc11c8265053e08040a481cb04c101561318029043601ec2e9804b0036371c1f780bb00aa1a14341842700c208cc11a822500b1018600d82990942454c0e781c700c248c202ac05504c600a410d807b1b8e012c1f780bb0bde0c1c140823304722b3c1be80f3233a42ec7be89e11e0501561318029043601ec02a856b01da1a0a02ac27304c600a4025821b00f6371c1f780bb060e098c014821b07de0a042f78053046608e4567837d01e648247c990cd00aa3c0a1f7c2630052086c03d8dc70ba6012c00d884b268e0894380803102fe076e1d8836704d507260e481db01dd0dee1bd83ef236e1b748d443ef8db61b848d643c780721f421c2c141029a01421bdd14b228e1b648a14055855a015433e429fa1de09a48da426584ce09cc85691091eda072c87a42619f0a09a47b44201a1ce09a48c341cb83960a8414f4149a15609a4860408f811e02ea099c4ab280504263b9868300d712ac0c8405987aa4bf201bc21d07e2014409981aa806b1dc43964029805200dc56782630212098401a809101e649c411f81cf04022fea01bc05904c600a41d8803504c20a2c0358265006e0424212814920b600f4834866b08ce10cc8b4860b20b905260148261051a0164993856b01db1dcc766405984c60fbc01ac109078e042407680eb0052033406e8261006e0ec402c8f5b20d641a411280f704ca00d43e88ba520b9016608480eb01ba00dc1398f6108d245a483f842500b22a74459907882130984048802904c60dec0a48109159e0e145fd81f307ff1a14a0441098292010413080910052006c131828b051a018c0848385810e05260a4823e86f700dc83082732121052634283ff04c205240144379839e071c0d8426f84de0e1457b426f86f60de45854261806e111c1304265806e3ed41398fa480d7024403587a8836b0f2c7d540e995620ab4644403784e209bc014828104c646d401b8acf218203a4066829903221b4c132924910e606d2132ce071ace3e146d491908403109c10041cb853e0ab435240e984e209bc1318029006e2b3c86080e9084a461c01f91b50c1a10cc33580f399de2d0a074c26f04e2098c8cf868506f900de079827104de09948788029236a17dc0748f85006e072c8c384251f0a46d48cf84fd2322108427f41cb81d23e148da85f70396037423488b322d201648c841cb81d2052614590c881d30a2c1d8806301d203dc7fd823705c64522079c27104de098c13290f107fe1a14212918700520a2c1d880f282132fec0f681ca81e746d42fb8091084e46c4203818b00d63fec26382e305ae452488e81090292468a035c09101e6068403580f6880f1ea45fc43ff84c60fbe0e88b4286fb2d0c9609408860f4b8c5a1425998320aa45524257a2960bbc7ec423186fa4682100c041038e0a1c08b81b08153114c054407786ce06ca030c0ff0361015e01f860b0865015602b803900ee1e4c3cc9249101e087c2e0889c8053101c0308263060e08041338273207a3d8451f85db0052109454e907904ae03741ff823f064a08c402a88b284af095c7b24029880e098c100826704e640f451f85e3013642241838f61012209640308b9b08b2424484781bf005208fa100c307080e01848348f5b20d617c4134903507de095c06e842f084a416c01c8dcf0fa2080482e841f205110be1f78061080e0c1c8358269206a098c12b81fb147e176c6c18bdd085d0fbe203906b20d217c41838f5b1eca03741f7842520b600e46e787d104023c9c82e9029172a45a2183c1d11eca3d8c793425784c628fc2f185db0122096411f832504620054010864d1a4e2282014c0dd060e) (ReplayFast.packedGroup 6 0x109c0d844838f7245ec38e917286df0dbc60f43dfa5420f7a23ec70b073111ee2ad8cce862f45a418b416181420582239c1c726590c5e5ac83f71b6a185c18b43dd87ba14721cac80b0db20e52236c69708ed095e12b904e88c71d3c55f41dd805e15740ee445988b230941c18af688af4fac22b445986ee2eba19dcc25183e154c60e42eb85d61f5a118c23120c1088619d8220883f11345d48423083d07f63a38574820b041408181fd0581115e6de839c88a3008c86844478ee21bb221dc57116a510e63a787490d4610c21e7c491079d10be57f8b04883f128c271440784ca0d421b5d1ad1fea13248d340e3894a038a145c5bf249a505a035c5a100d509be2b184cc821f0dac0874025838e00920bcc1ed02f109561378254826b09f409a41c384f6070a03bc28b00ed0fbea0284a087db174c24142478bc6091a1ebc02328490f2e1bf83d686e30dfc1b8428d8d3e0a321e0c279208d0ef60f2929284d70ec4135439b8046340a19cc12d06710e3e9c180bc86ff3e5405e4369870618fa142c36905090df61b586bc8273008c09c42e985d20bac7f641a7a70602f40d341b5836a41421b0caf5281e30921adc0bb183a2bdc9f98c2486af1d741f6435195ae114202ac055063a2f9218ac31516110d3e15f8dad05810d266428b05183e313c582939517fd0cce3ae86af0dc901ee03d8c84864f308c28b8c18864b2c0428a8b0886430d9428441a786fe069a18acaef161616dc574431399162c2453c8c02861b2d5c1918b7285b71b146df426996ae09a41004045808a01ca0ffc77903fd0ac610e83f100c6423c101427180461de4138425584aa1f245b242ad8ee61cba154c4230a910a8601187790da10a361a682c084e304e4344426986ea2b62133cb6916de145c5b9425586ee0dd456f422b845609545cb8513170d095612a8511171108ae5c1822b16fd0986287926d0651096e19083a084b34fac24f80e884ab145c115c51516f508065ab8ebd16dd06de0db83271616155463f4185830a151a071c49f01c507f61d6805083f701240c441dd8aa22c920ecc03f137905860b0843c838b14849fc41b5836a0f2c172901483870d2416085e30e01069e31d836082c301240b0419f815a028421d41918c8a15044108d5080d7396c2b08553164100a623881fc804700a49bb806b0045049695492448047008c7b240298052021c09280231e890496011835081d31c4c790406b810e00a6014806b004603a43bc8683024a12aa09aca3f0ba64b32092c3331ec903a6011806b04c600a40c8856b1ec902ee61280b78d5e308a03dcbff016e2f82035d383005100de2e881aa805304940e18029006e06a4189403784c604940e18029004600dc0ec80bb0322012c0cf8325048208a411583ab0c9a205403d8027084e4b342ea806b073e0b143bb9309092e4b5a035c3ab00d61cf41de81fa80d70eac92781c500d601cc187835a81771df40ee407b824a32fc01b8023034e098c09281c303b22054046809300524b3403d92690096193419292f9281204d410080e901763d6413490fe83f706b40c9c30d06b500de09281fb0386008c0148263014202c40568193041210e41928941056208ac12a8777045200dc17a839e84ab2e7c39f877715ae0c541cf82b707e9076619282428387098c0c9804b0052070c0cf8023024a0eac19881f7048206ac2e892cc8387049465f812503f6064c0258209004600a41ae8263014202c41cf81d908aa109c20e847126960cc40b4843d03861d6c287810d026a08049ad819718fd08065dd82a119010766011819300524b342e8812503f60eac84781ab039b0cc4120419384c2049209acae105422c1a092c0231e4d03c635d81cc80ef096c0e38f770bb606aa035c747069a0c5202cd059207e0b6c7d140338f2a04d2011c05926ee0164417805900664a1c111933b00ce07549a0865d0502008c1318685264e500c22a877f00d608dc52a8077003901ae02c803326764c9c3bf868508aa1974a0192870446019c06881d5038e4d0414080230052098c1d083d500ee0572019c059105e01649bb8032808b1e7c3668360806700cc02c865d0502008c014826300d6011411a823918821284938931f004e00840e381d507420e6c9b08685264e11543bf83d502be01de287802906ba01dc1548c1f184a308c5e981e901571aec18f881680ef2a4c05581d880d700cc02c865d0502008c014826307420e6c1a48255069e020404281ed06ce0f5403b8457060e03c4085806b20863124252818b0cd61a142128a9d024a064c138912305ae400a0c9d06f20563cfc83b412587b604944039255032609c48119459200d064e7d494591f6501ae131802907360e84019808500ee43f411e8159159e020412a828100460f541a482ad00b2197433581af09261a1499384250e7e01ac30482591ed619a42a084c1086609c401e8fb680d705641818259181e0d5c383403380b24ddc02c882f00d60164014826318820e841cd8255069e00cc120804b00ed00ce01482630742016499381ed1cbe00ca079c1e90a061cd445540338052098c1d0828100460f540f68059046649c40ea815d0a1e4c9c3bf868500660c6c1cd845506ba06bc20e934b03260aa46128c230636307c0798c1c8327143c0c981d99d7a2aaa0c9caa115362a7c54c80f38aa6)))) (q (q (q (ReplayFast.packedGroup 6 0x31a45838c2117c6300464381e3050900de0438011006e07d40eb816301660634007833708e2008c133403781d600dc014c01103ea058c8168028813f11647d8804d809a0dd4257403788e200440fa800f01ce07ec04f808708aa4fe41988337063600da04fc08703ea0574096812b0ab2027a01bc023045609a2008c0b3010e07d400880a101de0724928908f0192032c19b82cb0092083c9178243043600dc12040a1815a40b4073800f03ea090410e83f1014102b622a80110d2614b405640a183f6067a008c0a10482090c00781f501ba35cc066852326e24f5c06792eb074209540088f6b1f0e46248dc83c72325033e23880cd8142090410e83f10486012c00781f50a5e2e2c09881ad019a494484782b1041e033c10d40cd83ea0284121804b048208741f8800f1716039c0c440a186620cac287800f03ea033423892eb014102b618d80ac8143008c05040cf8ba24a3c0d540ad8a1e0fb2050cb69168a2d5c5b98ad901e22dd204bc20b00de00c2039c74900e501d60a0820d00ea0e140c1809680fb1cac23e8730808b0114286400f8162021c007812f03ea0ebc0d6832b12ee157c1e982290481003e04380b3001d01368318af6801f01f400d81f5019e0584067807d003607d40078e9d219207240ae81ad034900a605080ad06cd003e067807d066e0cc422a804d03ea4e0c07b93f90386043422c80291dd6003a07bc455063600a419483ec819f01f400d81f5019e047c08c83f501de033c03e81530a5614a42878455082601541f640cf80fa006c0cf8529019b143c0fa831b06624e0c1f6845501de033c0118b6680fb021c0598107019a07d40ab83ab028e01f42398163259603dc0b4814909ca090439e8193073d051e083811f02ae1374921852b0a52033408c810d06ba4e0c81684e507ea0e7c86493eb028d055e0fa80cd205a05840fa81070232047c066902d07ea03bc22a83a107320eb42be810d06ba4e0c2958385030e003a083c087020d042e290813102bd041e066902d033d03360598107039e032406580cd023e07041e9820d0215033608380e7019a013419881cf07421614215809b04b61e542754107810e02840838153005204341ae81f527060cdc1988399039601e40c380ef028f1154007c023001d041e0fa81c506620e641d0804d03ea051c967810722160834056853a828f0cc41cc83ad03ea051c0ab834b02fe03bc0c882090096491411980310ba23ef423483f68323013425280dd048e2a740c84247a7ae08fa0e1c1c309621cc20e5c3ad0731003e56c8b7316de2db40e5800e83871cfc3a3872c802311640088459236900468c28f830022463a083c15d025e091c16a4099820e02642a18416809b021c026415b9bb634bc3668b32809b07d4026829f02c6137c0ad404d8162013408f811903ea053c21280ef07ea006c10680c90196083c84780b302170cc412d40af8be60e3a026c04d015e181454b40af8662109418484d10a5614a426d814702b2423c02681f501de02bc00d83f50216494419580b30e6209541f584f4815f05640a3850f065607d407780cf019601340e4908f24a20c6c9c1823f041608740d583f50bba042c21084c705660a340e180b3015e1d6c2018bab181a10bc81987fd0ffe1f9c4318bb307e62f82201cd9504d10fae1f581b687e7227c20143ed804609a21f5c411156d0efe26a82d4871f1b6435a4309810e4d7c04381f506110ca601183288643009c247832080672fac019437f84462b3a1b9c5f507b50b46168808306e50bd62c885950b2e325a129c35304a60bd2039c0730c3a119215bc2b709e10bb6951825684330e3c10c4077839e01da0ffc5e103fd0ba61bf83ec841f083c1f942e1817a4e0c4ee42dd8ab60faa0efc04903bd077601c84328187030c0ee849e854b0a945948b310aa62c8a152c47b0ac2155466b422f982208bc3a7835084af095c16e82e1054a3e92170c2e105be3eda12bc25705d241641768fa2808b1cfc02242b98572195c36e86e124150b8e0f48f9c85bb0b8c16e82e51ff90aee24d82ba86e70dcc1df8fd11f5d13d67fb906705de46ca1b9cff506e64192226d269089a198c1fe44f19ffe00c206bc0d724d1102e112840a875304041d444ed956230941578c8889c7093c26044e18062034c66644cd8c265062224c0d3089211321d8c3ab076242a2251c4e3099a128a26bc79d14ed01a6355806886e33dbc06a80d907f10af61b882bd098107be112817880d301a48b485d103dd131e29e82c081db131c07644d5857e1a7c1ac44cda14213b2263c371092a1306143829288f711ec66d44b7844a00c2057c23f065602ba034c6ab22d20dc40348292809f013c11984b281db0a4c0e781d501d912ce14a837105261d3c3a4828701fe2b8a258c4d725a1034e0698504895f0d7c57741a581960f4a0cec1a5033a014208ac60d022912b65f880830d3e4bd2254d06719fe460a250c7e71f3505f60be8546893f2cac2ab8b1e85ab020c161812b02b90b4624f82d105aa3232168d13305a2427a24fd1ad22360b6483240458e8e1d3c3a98044820b041416142eb9ed611640db858d236508c611882eb21260bb47d543df87be191a24ec08d0709126e24d82e7059e3f2a24dcffd059a447a24cc0231f11099613288b6892f006452b44918282121e0d687a8890b) (ReplayFast.packedGroup 6 0x2f407a80490a1e007c04784970f522cfc090808d0126022c07d86f1006a01440ab8427065201c635981310a120fec3a78d6e80a302f402993ab0baa143c01a84a50ba2013c27792851dd60144033c07d21664c2439e877307320a44313807e80a3143c37883a104aa0dec15291831f0200e41ee404f80a610ac05e84a307fa09cc39e87490d06105423b40358af637f43c484a30e7a09ca00fc0a5034206642878011017a03d4024811d0256007c1dd81df06620a1c24c401184fa074400890a9006a085c13c804e806b085c008827904fa02f407a804921521aac0b58083006a1c5404b802701fe040407e811900e2019c0c48361026e0a5411a822708e6028c0968d7300a104b629694090b1a11dc09641378e9e1d2435183c2812f02f400890a9010609e402481210982089405383d2806b029c00890a904f202f40248071006a073c07e84b7052501c605e8011215209e410b8049038e0a4c14b83cb044a1d3c3a48031041e2b8a028c05500e100d605e80112152020c024836704f205ac10b827d01ea014414380ff0232019c04b8235044e00d2051c0bd08ca0aa42a640359ae601c405e84ed00aa0db401a4071809a01c204bc279002242a402482170965020e07a81990342028c1ea8007067101c68a3913d2292041c7b9406784a603540a34011842e1a14038806704f209f405e80b9014e11bc20e8427010600441e98081045a0902008c0bd04fa09e40338071042e02e4342846f083a109c04181ff0d2e429c156804900220482041c697214e0d5415683610092069c85382ad27ee4dd434b81330d460404921812106f60f3c1528055228901c613e932300ce09e485383550d0a1154086846f0172109c156836104660cdc1959287062a01ec0cb8ab117820a8c612406780ce054c038406782ba019c965827d01fe09e402490a706b20b1409b82be80cf09f434b80ff04f202f407a80490a1e05440a0814d035a00c405c8d1b09ba148429590b30482019c04b933b086e015406e8c8b156229346124071809202f407f813f01ea052c0d68031029e4fdc342827904fa08cc1958083077e1e542ee81cf0a121064038415d80920204053820e826f029c09b4157820229ca07ac7570e8a1a0c00783b081bb120c8a591450e324522056cc8b190e19045b9405b866e1bc2002c337000a1bc200fc00f017a03d421e4005801e02f40f68005077603e2002c0b9001e007c00280d900b61df403f405b8172003c00f800501b2016c03f401f800a02b422f4005817202b4138800f03da007c0bd800503620e2402fc0b9168500160d7805f000a02e4056800f089e2d0a02fc01f014a003c02f83370595007e08d817b075a0e1408b8287001e02f406981a9028207b405c81bb037e019c1e484ad0106178c00f40ad82f60eb400780bd02ae03740ab8467001e07b40bd8485071202b41c5807e815b055c20e85250159055e296800f08ee02e415040dd822e046c06e405b866a016a0a4c2f725d1051e9dd88a4825b06dc8cd411f838e07540af409ba276052404d904d227217dc09690b10c1a051c89886770c4621dc94f809b209a00fc8929139028e44c401187c5023d052609690b12272183404d904d028e44c4097c0231a6213e2096d13b0136413489c8023025e04b48938147226233b4409811e828f1094097412d825e04b42129130825b1084894809b209a44e401187c510fe04b4444412f8136413489c85f700463d04892412da4ce1f0c8b480099be210b40044109829a0422095c00f022e125a084c00f0921026e084827d00a6449489d8343227204ac7b882352162008c33c860d137a188c439887724be492494f92630016084c140809a8257014c892913b020e44e2084c12b27e204b488f812b222e04240118139076a44e489d867916c24fdca0193d9110d0426096911f0256445c01183b505be3f5c9d591392276174c33c8b61214e04247528b4a825b44e4097812d224904be89d8679025e04d62128684825f04ac88b93f1223e0ed489d8429226a1cc438f8c50825b44ec13c90dd0c5e447c0959117076a098c0979127026a08d48588283025904d689d86790be218447b8412f8cf217c4274412d80d207445d3412b84723dc489d91390be204ac892823300a642c433c8f03050609e486e412ba27644e411c8f71020f00e4083411f884244a2083c6790be2008c0ee85c507bd03de01187d8813744a404d90dc81e306a40a5813f090d03be9398d21069d039e42a83e081bb034c1c240cf8a16141c39f87470a9606e2066c08107a9032e3ca93eb156d03261b08349167a2b4a058c80507c102568298451229d01d610683670161007e0a0811b022e07b410680b1003e02540bc80748163097c12e8287036502b61b8873281432dc452e845d16dd027e62a845b1549017e02f80da810f0f145db4079874e0e8c5e94077960e293c1578af680c3162c398403796ea2d142db8b4c8053066c03c400f8162021c01b81c9010e003c0144011a4ae04040c282ea801f02b4008806100360cdc19890310166003c0fa9383027e48940248d1b035a03f40ed81bf014200dc198800f244a03f40248d1b013e2782030c331002240c4059800f03ea032403080ad027e07ec1358077026a08fa064c331001e02b491280ff01fa096a056c037002207d474e815c8143)) (q (ReplayFast.packedGroup 6 0xb7207ac10915f902a625580a880b3016407a806305ae026a07ac2d90491007e07a801e805303d4014413381ea0672054c0f50151001e07a8006825f03d40e9412d81ea0622061c77f08de15b49ac402f818639940178cb10ac232aa095c023167229741538b70802f005c01380ac819f005c06741158bee0452091c38b049a042413f4119871602fa085c85d25220652084c233042e085406640fd844605ac127835081f303d40f68176819f009c271408d83f20232056c40b07dd004e2b08012801b03e482a40019ff203f40068fa500023d4c05680231c3102b600680011ff63d4c7d286770f76495460385c5004611d2000c0011fde10a47fd800d1f4a17f40008fef1fee10847f8862d019e3fcc33b80630e32190c4409255110a222c0568ff502b2095a056c4bb015900367fc800d01fb3fcc067c001084a3fba006c0cf1f763fec33c85f11d8a21cc92f924900163f14000800d1fdd033e22a86851ff619e400782351eaa3d4a000cff91ff6000423f8fa48003033c7a98235000103ee33b81d880033eec7fd85fb1ff219e40008fa507361eec92a8ec480033fec7fc86791f7617ec0008fc51d8a0386439925f2492002a000cff91f763fec33c85fb1d8a26f443988770002492494f8d3307ae0a043148878819f3fec0838ff8819b093415e409fa6e6003c22a8347019e05940708c69019a027a067c455068e31a422a83470fca033a078c55b02de078c44a87fe81c3033c22a8347176a0a9c63440cf88aa0d1c0078aa4819b0dc487b40c9801e502205fc24d06a6073c0a340318102021401840b7801e004205ac1b7019102be1b584c3097a46ca056c6d9015e171c31040a38036052204ec0f501e1025e2fd8212812717d4a2c401980320c82045c0f5013902261d98024810f07ac00782e2810701042244025801e022c04490a91106024c854808911064b54012850f1526124c60f81e9174e01cc05f808715ee020c5e993cb0155021e35789b3135e15841de83830a3e05c442f87350e6e1bec37c889b0dc60f5c2f8868510fe11542338869182e182c6e24025812e42a40129373183d00968548883004a021c0494025a152220c0128093a76a3092012c32b0b42009496a8ba721521c540418af706b629e47058bf310be061c389883b0d0a119c60b831705a62fac2008c4b0a961c442b8847904de3062012d2d52152220c54980bd08aa03843438c250176024c043875d06de020c195845915ee0b7460e8e730d62103c01282fc810f022c04b92d517a616dc5f980551526024c60f81e90772306438a80bb215212649e587f5010e1ca405c835a812f42a42798d9081274dcc854408ba152022c85481eb0112220c96a8323012e028c55883770d5e1d841c08ded0ffa1ffc3fd80871552226c4318891065e2a942458093167a235422a850f109a4b42049c561149e15d439e809281474ed48544097a1520a8c04b93b51781025e151832306ee1abc3b0838101e637b43ff8087176a2ee4431848b2152025c28793f725a1025e5ae831915c211547398574811342a427983370111023e18e8a7a81071c5405b808f06ba024c04190de811f126404786ff17e60e2c0418092811f4b5460f808f152607a45d3875d0e2a42a45e58a6f0a9e0cec60c8219182e024c32a88270e7a10049ab408f9896023c1934083a462126405e8083016a0ada049c5892151023e0f6832b023a042a046c5290721022e9b9909a810708a439f8d8c80fb1424283861707f501d63b68803190101ce03987670ed2307a039cc830ede308a038cc1f08ba3082035c34707d1019e331844b0c36048c8b380670d0a01fc0358331047901ae2e88409039a01fa033c6850cc6112c091916700ce186c854823d04fa0742033c3312151018e0118063200a01ac7ab806721a23eda035d025204e01c4031c425204e409403590150cee10a48108063203e168c8ba8c8080c701d47ab806307d217642e89025204e405433b842100e610a4810900d008e01ac03e942720320614872407d80ea3d5c8129027202a108480680671f6e40243058813025d01ce806901500d601941f3826d2011018e80a8429204210848069025204e19dc03a8f57008e01ac6b683e509a2406429982e118f606142a2806500c61d1c39e807280eb01f406f807480fb4094813867900462d040358aac80eb109480a406ba04e01ac7ab9025026a01c6083900480d701ac09a900480d7019c2288fb680cf019c03582391fda04e40118b7716e215ac09986830932248c443406b804640949c18b6316e1019e81390250cf217c401182791f8e33d443f925f2492002c11a8fc080a71dfc2c440518e9236f4319403580d62c9a00fc031000e0d946ba80ce802300449d585d3003e0f040488049025601d200fc03502a6014401a801f0342066405e80f50482080c24e83d480a3054401ac01f017a00d4027c0a5019900d600f81a1017a0124052843d00220124119812b0662130424c401f803e00449d585d50ba2014c05e80f50092023c24b87a9167e048404680930212022c07d803500a2013c9428eeb00ce1bc41d08255234e0dec1524051809202f400880532756175407a849702122cfc09087a90126023c046808b01f600d42e88157084e161403883fd083e1a14378940924060ae4056401f80224eac2ea85d100a6) (ReplayFast.packedGroup 6 0x42ec2f8860b0fc60174439800f27e249245578c230546087a032c04f005e1a141a380c880af015c8cc404f884a00bc00d804f00ca0f940238421085210c41f3806709ce125424680d30899019e21083e70e9e136421c8b3301fe13340414065805e013c333852b018d013e017804f08420192027c02f0036011c214842107ce035c22584e109ce123c027403593c200d417391b280cb112c290804f80ce5062017c00f00ca024c0ac8155012a013c02392470baa08dc040842906620cac6b9807d04420b4401780330582008c073871680cb024c0ac8155009e011c92385d50ba235cc0328d2f046e0cac1988acf085201f4017c0af0e62088427a80cb05860414144802f004e036a04ac3370127013c6b98256809f011c6b9804f029e048407f82c8809f006c0274091830214e202bd1410dc2467201ecaaf190e0abc6114011802210940488f75007a08d48298011229e45b48b780231f32015c68191570f7a1f7494f809722b100f611e80911eea024c07284088023457c8b6800f014e453c8b78677012a42d407d9053002226f401e8008812b02447ba8235012a029e342800f22be024c0488f7501ca008c03580a08127003c131809320a6029c868914e814f1094049905322de17f405e826301223dd4072915f22da029c21091591fc618b444494570f86455c5e6806507d20f4c004409381223dd411a916d216a183413c916f21c20384a2e404380860482048d16d22de02448af8677012602cc3428f5481230244212914e8127024c22a8f990272008c5b8856b276a124c0a14093a2be037c011814901ed0246083916e809711dca0481b4808307b408e81c4807f088c1748265042e3b8a005c52505b5001e22280068013002c00484271fc1002e0a580911fb63fac01f8fa3009600247f08fe90cf2041c0928f5110fe2204075823524be492492a8fb90126002c7ee8fc3078209e4020814503e604dc23b403f80463f6c01f8fe9024a20446f8414b9fd23f9c0488fdb1fca12e47f585fb07b6202494f812580123f8401186790295024600484251fc100260488fdb08aa0022048c1251ea23fac1ec84fb1f4608d40488fe8824b3fac0838fe881233f6c7dc80fb1f4619dc0488279086a3f0a048cfb90c1a3f6c33b945d07c621dc1408283253e3f0c1eb809113b101063358feb00463fa43428467008210742128fdf1fb6025c44488810f86495468180931f4604947ee414b812e10747ef400982963d447f484211fd617c47f0867f00463f7c31687c528ae21fc44488811fba499c3e192551d8a3ee411a916900123e8a0a5cfe91fc219fc06f868501ee02cc5564149a70629720a3c2e9080d050e5aa820081f33dac5ef8bfd056a026a073c24d04fd0316185830f047502de09f81788007000c3d840b18006223a04ec00310d902660a9887480fb08fc0a1814f06f2051c11f4061801e4afc03e8061072e2d0a03ec7730dbe1a0a01cc11b01f100a60d18028800f01f41fc4003800e1094001400782920264007800700723a1c25d84c91d0235040088d8905ca054c7124039800e003c04c8149098a05340af80111b4a0b940a98e36800f02640a880070072003c058801102ba0524001841d05ca027479980b71d9102760a485ff07c2202c42b880524ce164c2c880e70aca3b54720871d081a39846fa827b013902c604c8151000e00e400780030292164c2c88157016203140a59267106a120420e816524f63b54799880b081a215c6fa856703160f041778db0816305440038039029217fc058415d829236940738db082af05246ae80e71ad1054604c800302923a4c0ab8e86800f02640018149000e3a4c743815102af118420e8e7082a3001c68280991d0e052425d84c91d723a02003c0990292001c262814d02ba057a003c00f0132000c0038f3302ae35740088da5007e05420abc0991e66000c01e8151816e05c2003c149000e00f40738d1f1e7a052401e80e702c63c940ac82e71c81001e00780030292055c0b08151007e15a40088d591ad233a40ac8e1d1a6e20dc42888530db6354c9339255283610146a280071a9105460a8814882c3052479e8177007e039a0a8c0e71ad2347c0a88f2482af05240b08d69002236c401f81571e7905860a480e702c200fc0bbcd63002236aa0b8c41d1d91039e2ff80e68297052c40c927a82cb05242ff83e11016215c00180b71c3a3c147648ea9000e3c6a073c0e71c39031626585950b222acc73440b7818a101204cc4270007052405b8099062212fc265828f0006003c0a9801105f20b9416340998852026205bc099016e10a418840b78132052415585f9016e0b1c01f816507c102de04c8149055602dc001927b02cb2014933840508460a7204cc14905560bec04c81650622387442b880b1a2e49ec16380b70005059617d80990556052421084610539026615581490e3217e426283110602108414e867909a5001e280844107f20bd404c85b5000d058e25f815682c316542c886d90a32210c1b9415f897e1f6a0abc5950b22055a0aec1511a25055e1ca8dca829b13142658d5c82933d240a681491db10536316840524ce21fc1eb8f428297165c2ca848880af19e402b4149883a0a6a057c0af0001036e007846b0efe4c9c06d4147801e02f4042808101f104de00780bd088a019407c413583c2))) (q (q (ReplayFast.packedGroup 6 0x8c19b803d003e29ec54990c7150e1aec15a81e3076e05b401487fd0ffe1fe454081f115461f9c41487ed0e6e1c0c0de812917660d043e5828b087d007e009802f00c201dc18d8b43004a03d419b803d00f201340f0801b02da007c5e982b50052305c01880c11b92000e3f380028063004c017806100ee0c6c5a1802501ea0cdc01e801b003e30843b2804d17a605b415a8029182e194435d8df9183a04a460d834f006207e429182108063305c0218c2108ee44bc33c912c80532b3c355821d048a42045d9401f805e004c03080771686009407a801b03c20c6c19b803d009a0abc7e78be30ffa1fe415a87e70fda2ecc1a0821d048a00d200dcbf3055e3002000c02f00262d0c0128001066e2bf477184ab0031000600d82370001006e11e802f0026018403b802504460154004811321a615f402540198ee2007a000c035003208f4030823f029e00bc0128acf00262d0c0678afd009a008c05e827b0036000403b811321a616142be8159006212a4014843b13c23de201ac019047a08fc0a7802f004a2b3c0098b4315fa0a4c14a81c70e9e1d043a486650656056418182070052032401a85d51c8a0b046078344806b2d0c0128acf0526071c1038029052a19943a48741017a0f446798ca30b0a038c8694019805e004c5a18025042e085413c92cd00323a8c14a4019804a01a403087150046088c112823300aa028c0269147229244fc33c85c3270a517a00bc215042e088c01c4013805e009432e8013276a00946208034802700bc01293f70c4e00bc0128c4100a601cc85393f70cba4ed402a8013183e2aac5f0807b190a0ddc0f383b7049a00ec3fe8295094231c2009c02f004a19749da8c4100a64fdc853868508aa015400b801916a200ec22c8087008e010400983251d7901065e98a85184500660178055004a02f486f805700820064023804f006e2fca027c01301720c52023cc2519160f3475e4041a1be01540278c25191631b428b8ebc803301542528f8d0032011c0188245008202d2027c05500d631ac0278c2280d703cc03540198a420062035cbfd0b6e2f7a023c0690d562c3c07780f880774dbc12681cf03aa01a49b6403797a616dc611402fa6ee01ac0b4877726e20cc40fb81d10d26008c017812b01422dbc52e8b7516e603641bf86ab03d200dc5a2830701560214130402f80d605a43bb875b03a20d749b8833103ee1a4c05e8a83070e01f401d837f246e1aac023824500ae00bc6448c8b17ce301422e807f02e500be02b81e5017a00bc6008c0317a2117403f80aa805f158405e8a79005e01fc95c405794f62abc54385b7156100ee34980570102020c53c81e50ac24ae4357803a80fb3204555807b054e0dfc5dd406b82d21ddc9b8833103a21a4ca04807d15060e1c03580570102020c53c8c8115560a9c5dd4083949e2c1c1538ae08103300454382a7174501aea04833115061ddc1c3806b0eb607dc05e8281111a48dc023807b03ca01fc2d8885f10b61f9c4128081156232245f38c61180a1e0c18f940108861f2a040c1e501562f8c5e88a3b14f501fe287851707222f7c5fe85b718d901f69b8940908ee05a43bb83310d26008c0958b7322c622345a2831f22c901be024820e80d70c4c641402f83ca00ba033c24d01d1010e610845b152500a60598476803f04bc01440078a4604c40428043003e0404003833f25a1002e19b800a80cb0e344524007a4ae04b40908101000d010e006804280c714ac573936f01aa047c06883d280b31bfc45b93110d6e0acc3f780b0807305ac1278146805b0a4c23182948053016403182e500c9009e0f98c1e803f009c1d4400d822e046c016813f001a00e4099400d80c20034014802d0662054c19b8117023a046c0f981ed001e02f40cc80b9014a107400f8b551ed6303c8d6400d8d0a02e40168331001e01fc016813f022e046c0f6800f017a0a1c05b8067001900a608b811b005a00a401cc28706620092016c02d03520742016c039004a016c0a0852506e200b201cc03900d60504016802480d701f40f6926d00d500e603e803880d701f408e81f30a5e303c871806a807309049eb8131022e046c00780bd00de45a4069803880fb003c04080bd027a05e4012406b80aa0042033c00f017a07ba016c00f017a0ce40bc4015802a08ba00cc02d0031019616782e71f41018e031809b059a016202ec08f1525015e6448ab1054e2f02027c55d1679011e1c38393062900d601a802322c62dcc5ba938314ba07cc9bb8b6f16aa2d5c18680f3070237b45b48b6b16da07f47c640358046458c5ba938314ba2b640f0838326ee2d5c18688a30ff622441258b6d01864f2c5ba8b6f00262d5a017c10b0779006e017814f003500be007802f006a10941a34035803608e40278035084a08c201ac45507fd006e9f8802f0036137c12b801b005e137c00783e5009e1094342805701722784210800109b61cc42688047046a09e402e816b01da032c0359409006a450202ec0010e62135c06e82bb05ce02448d990c3234a465c879853305062f1a02bc01b005e0f9426f840904ad006e378802f00ae006c040808b07a5015e08f825700ae013c18b802f02b61e5415d4057801e015c027805d258a11b202ec057009e00bc012823524e20a643f5847680af08d4032919f233a46648c5914100ae) (ReplayFast.packedGroup 6 0x45e98a931686009400f8c25017616dc5f9812300ee116409a8c1d00ce1e542674003866e005c0178009000a2fcc006821d00022f4c03c8a93004a01dc0f0816d002a0ad40014015805e2d0c0048a9300ee07840028bf3004a0034113800b017a09440268015042e09dc054922b184a29e43af810f183e149c8694015805e2d0c0008025001a0014127806d002a006404c805a802b00bc0028001073a0bb2001c0690d5600ac60b8c1b01821afc0948003060900160058009005e00945a19339182e19441268069001a08940008bd300f202f419b8005157a00ac031807705ee306c869811310ca1afc612875f14be307403382590f2a346c388841b17b5003619b802f001200945678c1700862d0c11e8217042a03345f9800d183e02f41748453088e016c612850f0a560df4869400d805e2d0c11e8217004a02f417484530de60902000c02f004a43ec0178009000200342d080268003002c017803d0eca002403b801517e60e940058009005e00941bf8c170ca2088c5a1832b000201646124015805e2d0c00a8024801b00bc0128b43001a005e017805e801b003400ac24d1381003601780770012307c0058a93004a2d0c5f98a3b00023092005c009005e3082004c3b31686022405e800d00120054005824d00d209d453d805d00662ac41bb94130ffa1ffc3f387ad000a0cdc031802b00ee434c5538cb714a62aa415980668017002400a8aad001a0ecc0448a8706be002c034827514f601743b687fd0fce110c0158aa68017002454383b3048a005c53d805d001600560f581e3155607cc527400b87660ad41af8009155a008c3b68ab10ff201843f6834100ed002600683b30112079c157800b0042006c00a824521f60d7c1d98be3063a0ad40118c8900c2007c03b80090682044c3f690d30ff215f403a4023856a0c741af8c37282500561d9802100360abc0f3800d011201a4355827518ba2f8c060831d002a2c1c0308c89281a00d200acbe3056a05b401c400d87662d0c044800d002a088c016824d00460a4c14a835d039e4e5a016c08907660054111800d055e079c01e832300360d7c7e787f90fda00ec6448031005a04ec1228c73272a0e0458381f3190100c61d9803d064600340f382af00763224357801b06be1bfc1ab854f1f9e1fe43f68b430112005411180cf06fe0acc93980310f8e3d9c5838c7b048a05f4028829480770ecc044801500022d0a00ac00d055e079c1d9803d064602241408be30076006c1af82b50b6e3f3c64487fd0ff2018400f87e70fda01dca008443068200543e5824500d2443a01dc00d00430abc1d98b430112008c0198377191100361d9803d064633145a18089004200cc5588377001a04640338077155203c4819400d876600f40448b43002e00840198ab10d5e0ddc1268cc50f2a0034084812304fe01dc1a681e305ba2aa425a8456801b0ecc01e80170f2a02245a18323004200cc558837714f61aec0068cc500122d7c1c5807703c640cc08980f1094e434c554850f0ae2139a010c3b3007a005c53d800d064633140448a8700ae0d7c15a8061003e01dc004903302da044c0f8802921a604a42be8aa708ee50241a79110802f0ecc5a18089017a0cac01f400d809204341d98b43011201540068021055e1bdc3a48a7b015a03fc01d83b3007a1aec1578cc5168602241d190330ff2027400b8651150e4ce45514021998a0ecc01e8049021a2d0c0448055001a0abc53d8021056603fc5f88287049a2d441498077043a40cca058bb2804329ec1d98b430112008401dca4f00c2046402b4021876600f45a1808903c6005c543806700ca2aa44588ab0801b0ecc01e810d168602245568be3001a0084011801b0b6e3224030801700ed0036556804907662d0c044801501fe2fc458382871c99002e02483b3155a2d0c044800b01fe0a1c056874f001a2fc40118e4d06ea01da006c32d01f9002e044800b04460bfa005c3b3155a02245a180210046006c5f182b5001605b4006402186ba0d7c05f8c0080170cdc5f1831d221a002c006c00d160d002e1d98aad0046006c5f1831d021a079c0c5839d001631cc221818f0fd1005e0b6831d198a2bea00ac2b3055e2ef45f18cc5076600f404480bd0f2a0dd481980230ffa006c16082bf0fce05b422185dd0bc617540108103005231cc1fd8044800302f4111837f0656189c98880cf002e031400a806f000100c6159836302da0ecc15793e50fda1fe47378031064600f2018c089063a43ec5f1402387662d0c15781e701120934034803100ee008c13a8be3007631ec0c3806710ca0acc644831d0ec60edc3fe87e714a600d201dc3b3006201dc0118b43055e079c04480bd02de00ec05f838d19121d8c37e836921a60cdc031403b876600c403b816f055e2d0c044824d004609d45f1933918ba030403481e705660c7401cc175006b00ac63940318766017a011ccc5076600f40448b43049a01a415781e7064640cc3fe87fb0fce2244011816b17c600c46448033867a1c2c1c68ea080631aec19186af094e092c2878c7b00ce0acc0198a5318e5008e66283b3007a0c8c81987fd11361f9c3f08b43055e0a8c044802301ea3224357813518f6019c15982f305e204441958be30d7637245d98333024e045200fc061005e004c5a1802501ea013418d80770502)) (q (ReplayFast.packedGroup 3 0x940088327189624dc0058bf3058200dc15a8c252222018423b8077009a05b4014400b801200bc001803d000e307c002800100aa00446258131064e2a4c0388b43004a02f4126803300d20ce429f801d06b5001e001802f0002015400280091686009405e81f303f2002c008800d18a637f40038204801b02f404692370f11002e0178009000600945a1800100aa2a4c01e81f300ee005401980bb184a002c5e9800d000a143c29490d30ac6296200ac1e103f207cc02a8bd317e6013401b82b502da30940148207182e148c0608175183500360f0802508b6305c04f9339050a2fca002c00b005e000c01e87650012) (q (ReplayFast.packedGroup 1 0x7a4002850f01560c64612885f10ba018401987e7252201dc5f9844302ce306c29090d2800b00240178a93000e01c460f800300020154002803d17a6) (ReplayFast.packedGroup 0 0x78013005e000c01e800900022f4c5498b43004a01540038c1f00e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30710 : (runProg 6 (evenMask 217) (s30710,get4 s30710 0) p30710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h84 h88 h90 h100 h102 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7132,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4648,(R Z7824 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,(R (R Z5669 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2550 49),Z6408,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3811,(R Z7264 u122 122),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1129,Z4835,Z1129,Z1129⟩,⟨Z2104,(R (R Z5783 u36 36) u100 100),Z2104,Z2104⟩,⟨(R (R Z2906 u116 116) u118 118),Z6551,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,Z7479,(R u65 Z441 65)⟩,⟨Z1364,(R (R Z5151 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2217,Z5988,Z2217,Z2217⟩,⟨(R u63 Z3136 63),Z6655,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4456,Z7692,(R u79 Z657 79)⟩,⟨(R u26 Z1518 26),Z5400,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u102 Z2388 102),Z6188,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3299 127),Z6835,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7169 u122 122),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),Z4684,(R (R (R Z7852 u116 116) u118 118) u122 122),(R Z941 u20 20)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R Z5714 u36 36) u100 100),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R Z2669 u20 20),Z6450,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3864,(R Z7288 u118 118),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1186 24),Z4858,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2134,Z5834,Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6574,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4181,Z7592,(R Z510 u90 90)⟩,⟨Z1401,Z5184,Z1401,Z1401⟩,⟨(R u76 Z2272 76),(R Z6026 u122 122),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3198,(R Z6680 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u70 Z708 70),Z4496,(R Z7717 u122 122),(R u70 Z708 70)⟩,⟨(R Z1552 u90 90),Z5440,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2454,Z6216,Z2454,Z2454⟩,⟨Z3415,Z7040,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3722,Z7216,(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z4722,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z2004,Z5741,Z2004,Z2004⟩,⟨Z2768,(R Z6487 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z309 15),Z3955,(R Z7351 u118 118),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),Z4888,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2151,Z5855,Z2151,Z2151⟩,⟨(R u127 Z3045 127),Z6604,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4292,Z7636,(R u76 Z595 76)⟩,⟨Z1468,Z5326,Z1468,Z1468⟩,⟨Z2326,Z6131,Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R (R Z6706 u116 116) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4545,Z7743,(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),(R (R Z5472 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2509 49),Z6250,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,(R Z7067 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7241,(R u65 Z116 65)⟩,⟨Z1075,Z4792,Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5767 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R Z6527 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z373 24),Z4024,Z7429,(R u24 Z373 24)⟩,⟨(R u26 Z1301 26),(R (R Z5092 u36 36) u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2180,Z5890,Z2180,Z2180⟩,⟨Z3091,Z6635,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z615 76),Z4348,(R Z7670 u116 116),(R u76 Z615 76)⟩,⟨Z1502,Z5370,Z1502,Z1502⟩,⟨Z2364,(R Z6158 u116 116),Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R Z6762 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4581 u36 36) u100 100),(R Z7780 u118 118),(R u15 Z760 15)⟩,⟨(R Z1736 u36 36),(R (R Z5613 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2533 113),Z6306,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3566,Z7111,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R Z7144 u122 122),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4656,(R (R Z7830 u116 116) u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1894 u38 38),Z5689,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2594,Z6416,Z2594,Z2594⟩⟩,⟨⟨Z194,Z3817,(R Z7270 u118 118),Z194⟩,⟨Z1155,Z4842,Z1155,Z1155⟩,⟨Z2109,(R (R Z5787 u36 36) u100 100),Z2109,Z2109⟩,⟨(R (R Z2910 u88 88) u116 116),Z6556,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4150 u36 36) u100 100),(R (R Z7486 u116 116) u118 118),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5155 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2238,Z5994,Z2238,Z2238⟩,⟨(R u127 Z3153 127),(R Z6663 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4466,(R Z7696 u122 122),Z669⟩,⟨Z1529,Z5406,Z1529,Z1529⟩,⟨Z2393,Z6195,Z2393,Z2393⟩,⟨Z3320,(R Z6845 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,Z7177,(R u65 Z29 65)⟩,⟨(R u84 Z951 84),Z4696,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z5726,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2700,Z6460,Z2700,Z2700⟩⟩,⟨⟨(R u70 Z284 70),Z3874,(R (R Z7292 u118 118) u122 122),(R u70 Z284 70)⟩,⟨(R u24 Z1196 24),(R (R Z4863 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2139,Z5842,Z2139,Z2139⟩,⟨Z2971,Z6587,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z531 15),Z4188,(R Z7611 u122 122),(R u15 Z531 15)⟩,⟨Z1427,Z5188,Z1427,Z1427⟩,⟨(R u76 Z2281 76),Z6103,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3203,(R Z6685 u122 122),Z3203,Z3203⟩⟩,⟨⟨(R u70 Z714 70),Z4508,(R Z7724 u116 116),(R u70 Z714 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5456,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2475,(R Z6222 u116 116),Z2475,Z2475⟩,⟨Z3452,Z7044,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3733,Z7222,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1046,Z4732,Z1046,Z1046⟩,⟨Z2016,Z5747,Z2016,Z2016⟩,⟨(R Z2777 u38 38),Z6494,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3988,(R Z7361 u122 122),(R u79 Z328 79)⟩,⟨(R u26 Z1289 26),Z4894,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2155,Z5859,Z2155,Z2155⟩,⟨(R u127 Z3056 127),Z6615,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4302,(R Z7641 u118 118),(R u76 Z602 76)⟩,⟨Z1478,Z5350,Z1478,Z1478⟩,⟨Z2344,Z6139,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R (R Z6711 u118 118) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4560 u36 36) u100 100),(R Z7752 u118 118),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2516 49),Z6264,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3501,Z7095,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7245 u116 116),(R u65 Z127 65)⟩,⟨(R u24 Z1080 24),Z4798,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z2060 102),(R (R Z5771 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2855,Z6534,Z2855,Z2855⟩⟩,⟨⟨(R u70 Z390 70),Z4032,Z7437,(R u70 Z390 70)⟩,⟨(R u26 Z1305 26),(R (R Z5117 u36 36) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2186 u122 122),Z5959,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3096,Z6640,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z619 15),Z4364,(R Z7677 u122 122),(R u15 Z619 15)⟩,⟨(R u26 Z1506 26),(R (R Z5375 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2372 u38 38),(R Z6163 u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3271 63),Z6782,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4624,(R Z7786 u122 122),(R u15 Z767 15)⟩,⟨(R Z1762 u100 100),Z5634,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2537 113),Z6324,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,(R Z7115 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7155 u116 116),(R u1 Z13 1)⟩,⟨Z864,Z4664,(R Z7836 u122 122),Z864⟩,⟨(R u102 Z1906 102),Z5703,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2610 49),Z6430,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3847,(R Z7276 u118 118),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1174,Z4847,Z1174,Z1174⟩,⟨Z2115,Z5819,Z2115,Z2115⟩,⟨(R u49 Z2921 49),(R Z6562 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u26 Z476 26),Z4164,Z7571,(R u26 Z476 26)⟩,⟨Z1388,Z5173,Z1388,Z1388⟩,⟨Z2243,Z6012,Z2243,Z2243⟩,⟨(R u127 Z3164 127),(R Z6669 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4476 u36 36) u100 100),(R Z7703 u118 118),(R Z693 u6 6)⟩,⟨Z1540,Z5410,Z1540,Z1540⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6202,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,(R Z6866 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,Z7184,(R u65 Z34 65)⟩,⟨Z969,Z4706,Z969,Z969⟩,⟨Z1980,Z5732,Z1980,Z1980⟩,⟨(R u49 Z2719 49),Z6472,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3879,(R Z7331 u122 122),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z4867 u36 36) u100 100),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2143,Z5846,Z2143,Z2143⟩,⟨(R u26 Z2981 26),(R Z6594 u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4266,(R Z7617 u122 122),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5192,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6692 u116 116),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z720,(R (R Z4514 u36 36) u100 100),(R Z7728 u118 118),Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2479,(R Z6227 u118 118),Z2479,Z2479⟩,⟨Z3460,Z7049,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,Z7231,(R u65 Z70 65)⟩,⟨Z1053,Z4760,Z1053,Z1053⟩,⟨Z2028,Z5751,Z2028,Z2028⟩,⟨(R u63 Z2814 63),Z6508,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4004,(R Z7387 u122 122),(R u79 Z340 79)⟩,⟨(R u26 Z1293 26),Z4900,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2164,Z5865,Z2164,Z2164⟩,⟨(R u127 Z3063 127),(R Z6620 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4310,(R Z7649 u116 116),(R u76 Z606 76)⟩,⟨Z1490,Z5360,Z1490,Z1490⟩,⟨Z2349,Z6146,Z2349,Z2349⟩,⟨(R u127 Z3258 127),Z6736,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4568 u36 36) u100 100),(R Z7758 u122 122),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5588 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z6280,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3521,Z7100,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z7251,Z139⟩,⟨(R u24 Z1089 24),Z4807,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u102 Z2071 102),(R (R Z5775 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2865,Z6539,Z2865,Z2865⟩⟩,⟨⟨Z406,Z4040,(R Z7442 u118 118),Z406⟩,⟨(R u26 Z1310 26),Z5135,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2191,Z5964,Z2191,Z2191⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6646 u118 118),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4430 u36 36) u100 100),(R Z7681 u122 122),(R u15 Z630 15)⟩,⟨Z1510,(R (R Z5379 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u102 Z2379 102),(R Z6168 u122 122),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3291 127),(R Z6817 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4632,(R Z7800 u116 116),(R u79 Z787 79)⟩,⟨(R Z1788 u36 36),Z5648,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2542 49),(R Z6340 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3593,Z7120,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7162 u122 122),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),Z4672,(R Z7845 u122 122),(R u84 Z906 84)⟩,⟨(R u102 Z1951 102),(R (R Z5710 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2635 113),(R Z6442 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3859,Z7283,(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),Z4854,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2125,Z5826,Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z6567 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4172,Z7581,(R u76 Z489 76)⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨(R Z2263 u36 36),(R Z6019 u116 116),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3194,Z6674,Z3194,Z3194⟩⟩,⟨⟨(R u70 Z702 70),Z4488,Z7713,(R u70 Z702 70)⟩,⟨(R Z1547 u90 90),Z5414,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6208,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,(R Z6879 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,Z7197,(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),Z4716,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1990,Z5736,Z1990,Z1990⟩,⟨(R u113 Z2745 113),Z6480,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3883,Z7345,(R u102 (R u70 Z293 70) 102)⟩,⟨Z1274,Z4884,Z1274,Z1274⟩,⟨Z2147,Z5851,Z2147,Z2147⟩,⟨(R u63 Z3024 63),(R Z6599 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4274 u36 36) u100 100),(R (R Z7631 u116 116) u122 122),(R u79 Z556 79)⟩,⟨Z1447,(R (R Z5317 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2313,Z6124,Z2313,Z2313⟩,⟨(R u63 Z3240 63),(R Z6700 u122 122),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4530,(R (R Z7732 u118 118) u122 122),(R u15 Z732 15)⟩,⟨Z1644,(R (R Z5468 u36 36) u100 100),Z1644,Z1644⟩,⟨Z2502,(R Z6232 u122 122),Z2502,Z2502⟩,⟨Z3488,Z7056,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7237 u122 122),(R u1 Z92 1)⟩,⟨Z1070,Z4786,Z1070,Z1070⟩,⟨Z2039,(R (R Z5763 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u127 Z2837 127),Z6520,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4012 u36 36) u100 100),(R (R Z7397 u118 118) u122 122),(R u79 Z346 79)⟩,⟨(R u26 Z1297 26),(R (R Z5078 u36 36) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2171,Z5870,Z2171,Z2171⟩,⟨Z3085,(R Z6627 u122 122),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4330 u36 36) u100 100),Z7662,(R u76 Z611 76)⟩,⟨Z1497,Z5365,Z1497,Z1497⟩,⟨Z2355,Z6151,Z2355,Z2355⟩,⟨(R u127 Z3263 127),Z6751,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4574 u36 36) u100 100),(R (R Z7766 u116 116) u118 118),(R u79 Z753 79)⟩,⟨Z1712,Z5604,Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R Z6292 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3546,Z7107,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3797,(R Z7255 u118 118),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u70 Z1108 70),Z4827,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2083,(R (R Z5779 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u24 Z2872 24),Z6544,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z424 1),Z4048,(R Z7459 u118 118),(R u1 Z424 1)⟩,⟨Z1355,Z5145,Z1355,Z1355⟩,⟨Z2204,Z5980,Z2204,Z2204⟩,⟨(R u63 Z3125 63),(R Z6650 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4442,(R (R Z7686 u116 116) u122 122),(R u79 Z646 79)⟩,⟨Z1514,Z5395,Z1514,Z1514⟩,⟨(R u102 Z2383 102),Z6176,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3295 127),Z6829,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4638,(R Z7811 u122 122),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1813 u100 100),Z5660,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2546 49),(R Z6346 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3614,(R Z7125 u116 116),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7135 u118 118),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4650,(R Z7825 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,(R (R Z5670 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u49 Z2551 49),Z6410,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3813,Z7265,(R u84 Z179 84)⟩,⟨(R u24 Z1130 24),Z4836,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2105,(R (R Z5784 u36 36) u100 100),Z2105,Z2105⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6552,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R Z7481 u118 118),(R u65 Z446 65)⟩,⟨Z1366,(R (R Z5152 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨(R u63 Z3140 63),Z6656,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4458,Z7693,(R u79 Z658 79)⟩,⟨(R u26 Z1519 26),Z5401,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u102 Z2389 102),Z6190,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3300 127),(R Z6836 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R (R Z7170 u116 116) u118 118),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z4688,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R Z5715 u36 36) u100 100),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6452,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u70 Z281 70),Z3866,(R Z7289 u122 122),(R u70 Z281 70)⟩,⟨(R u24 Z1190 24),(R (R Z4860 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2135,Z5836,Z2135,Z2135⟩,⟨(R Z2961 u122 122),Z6576,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z512,Z4183,(R Z7595 u118 118),Z512⟩,⟨(R u26 Z1407 26),Z5185,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u76 Z2275 76),(R Z6027 u122 122),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3199,(R Z6682 u118 118),Z3199,Z3199⟩⟩,⟨⟨Z709,Z4500,(R Z7721 u118 118),Z709⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5444 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2465,Z6218,Z2465,Z2465⟩,⟨Z3417,Z7041,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,Z7217,(R u65 Z63 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z4724,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z2009,Z5743,Z2009,Z2009⟩,⟨(R Z2774 u38 38),(R Z6488 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3978,(R Z7352 u122 122),(R u15 Z315 15)⟩,⟨(R Z1285 u90 90),Z4889,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2152,Z5856,Z2152,Z2152⟩,⟨(R u127 Z3049 127),Z6607,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4296,Z7638,(R u76 Z599 76)⟩,⟨Z1469,Z5341,Z1469,Z1469⟩,⟨Z2339,Z6132,Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R (R Z6707 u116 116) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4546,Z7744,(R u79 Z742 79)⟩,⟨Z1655,Z5485,Z1655,Z1655⟩,⟨(R u49 Z2510 49),Z6252,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,Z7070,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7242,(R u65 Z117 65)⟩,⟨Z1076,Z4793,Z1076,Z1076⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5768 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R Z6528 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z375 u6 6),Z4026,(R Z7431 u116 116),(R Z375 u6 6)⟩,⟨(R u26 Z1302 26),Z5094,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2183 u122 122),Z5934,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3092,Z6636,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z616 76),Z4352,(R Z7671 u118 118),(R u76 Z616 76)⟩,⟨Z1503,Z5371,Z1503,Z1503⟩,⟨Z2367,(R Z6159 u116 116),Z2367,Z2367⟩,⟨(R u63 Z3268 63),(R Z6763 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4584 u36 36) u100 100),(R Z7781 u122 122),(R u15 Z761 15)⟩,⟨(R Z1737 u38 38),(R (R Z5614 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2534 113),Z6308,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,Z7112,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7147,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4658,(R (R Z7831 u116 116) u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),Z5691,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2597 49),Z6418,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,Z7273,(R u1 Z213 1)⟩,⟨Z1167,Z4843,Z1167,Z1167⟩,⟨Z2110,(R (R Z5788 u36 36) u100 100),Z2110,Z2110⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6558 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z455,(R (R Z4152 u36 36) u100 100),(R (R Z7488 u118 118) u122 122),Z455⟩,⟨Z1371,(R (R Z5156 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2240,Z5996,Z2240,Z2240⟩,⟨(R u127 Z3154 127),(R Z6664 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4468,Z7698,Z671⟩,⟨Z1534,Z5407,Z1534,Z1534⟩,⟨(R u102 Z2394 102),Z6196,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3322,(R Z6854 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z7178,(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z4698,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5727,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u49 Z2701 49),Z6464,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u70 Z285 70),Z3875,Z7296,(R u70 Z285 70)⟩,⟨(R u24 Z1197 24),(R (R Z4864 u36 36) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2140,Z5843,Z2140,Z2140⟩,⟨(R u26 Z2972 26),Z6588,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4256,Z7613,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5189,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u76 Z2284 76),Z6104,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6686 u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u70 Z715 70),Z4510,(R Z7725 u118 118),(R u70 Z715 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5457,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2476,(R Z6223 u116 116),Z2476,Z2476⟩,⟨Z3454,Z7046,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3735,(R Z7224 u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1048,Z4753,Z1048,Z1048⟩,⟨Z2024,Z5748,Z2024,Z2024⟩,⟨(R Z2778 u38 38),Z6496,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3992,(R Z7368 u118 118),(R u79 Z331 79)⟩,⟨(R u26 Z1290 26),Z4896,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2156,Z5861,Z2156,Z2156⟩,⟨(R u127 Z3057 127),Z6616,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4304,(R Z7642 u122 122),(R u76 Z603 76)⟩,⟨Z1479,Z5352,Z1479,Z1479⟩,⟨Z2345,Z6140,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R (R Z6712 u118 118) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4562 u36 36) u100 100),(R Z7753 u122 122),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),Z6268,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,Z7096,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R Z7246 u118 118),(R u65 Z128 65)⟩,⟨Z1083,Z4802,Z1083,Z1083⟩,⟨Z2064,(R (R Z5772 u36 36) u100 100),Z2064,Z2064⟩,⟨Z2859,Z6535,Z2859,Z2859⟩⟩,⟨⟨(R u70 Z392 70),Z4034,Z7439,(R u70 Z392 70)⟩,⟨(R u26 Z1306 26),Z5125,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2187 u122 122),Z5960,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6642 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z620 15),Z4368,Z7678,(R u15 Z620 15)⟩,⟨(R u26 Z1507 26),(R (R Z5376 u36 36) u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2375,(R Z6164 u118 118),Z2375,Z2375⟩,⟨(R u63 Z3272 63),(R Z6790 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4626,(R Z7790 u122 122),(R u15 Z768 15)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z6330,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3579,(R Z7116 u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7156 u118 118),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),Z4668,(R Z7839 u122 122),(R Z887 u20 20)⟩,⟨Z1911,Z5705,Z1911,Z1911⟩,⟨(R u113 Z2632 113),Z6432,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3848,(R Z7277 u122 122),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1176 u88 88),(R (R Z4849 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,Z5822,Z2116,Z2116⟩,⟨(R u49 Z2926 49),(R Z6563 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u26 Z478 26),Z4166,Z7573,(R u26 Z478 26)⟩,⟨Z1389,Z5174,Z1389,Z1389⟩,⟨Z2245,Z6015,Z2245,Z2245⟩,⟨(R u127 Z3166 127),(R Z6670 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,Z4482,(R Z7704 u122 122),Z694⟩,⟨Z1541,Z5411,Z1541,Z1541⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6204,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,(R Z6867 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7186 u118 118),Z35⟩,⟨(R u84 Z998 84),Z4708,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1983,Z5733,Z1983,Z1983⟩,⟨(R u113 Z2738 113),Z6474,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3880,Z7332,(R u102 (R u70 Z289 70) 102)⟩,⟨Z1235,Z4877,Z1235,Z1235⟩,⟨Z2144,Z5848,Z2144,Z2144⟩,⟨(R u26 Z2984 26),(R Z6595 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z550 79),Z4268,(R Z7626 u122 122),(R u79 Z550 79)⟩,⟨(R u84 Z1438 84),Z5314,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2300,Z6112,Z2300,Z2300⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6695 u118 118),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4515 u36 36) u100 100),(R Z7729 u122 122),(R u15 Z726 15)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨Z2491,(R Z6228 u118 118),Z2491,Z2491⟩,⟨Z3463,(R Z7050 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3743,Z7233,(R u65 Z71 65)⟩,⟨Z1057,Z4766,Z1057,Z1057⟩,⟨Z2029,Z5752,Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6512,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R Z7393 u118 118),(R u79 Z341 79)⟩,⟨(R u26 Z1294 26),Z4901,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2166,Z5866,Z2166,Z2166⟩,⟨Z3071,(R Z6622 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z607 76),Z4312,(R Z7651 u122 122),(R u76 Z607 76)⟩,⟨Z1494,Z5361,Z1494,Z1494⟩,⟨Z2351,Z6147,Z2351,Z2351⟩,⟨(R u127 Z3259 127),Z6737,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4570 u36 36) u100 100),Z7759,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5598 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6284 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3524,Z7102,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z7252,Z141⟩,⟨(R u24 Z1091 24),Z4810,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u102 Z2072 102),(R (R Z5776 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u24 Z2866 24),Z6540,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z414 1),Z4042,(R Z7443 u122 122),(R u1 Z414 1)⟩,⟨(R u26 Z1311 26),Z5136,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2197,Z5968,Z2197,Z2197⟩,⟨(R Z3122 u116 116),(R Z6647 u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4432 u36 36) u100 100),(R Z7683 u118 118),(R u15 Z632 15)⟩,⟨(R u26 Z1511 26),(R (R Z5380 u36 36) u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2380,Z6170,Z2380,Z2380⟩,⟨(R u127 Z3292 127),Z6818,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4634,(R Z7802 u122 122),(R u79 Z788 79)⟩,⟨(R Z1789 u36 36),(R (R Z5653 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2543 49),(R Z6342 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3595,Z7121,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7163,(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4676,(R (R Z7848 u118 118) u122 122),(R Z915 u90 90)⟩,⟨(R u102 Z1952 102),(R (R Z5711 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2636 113),(R Z6444 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R Z7284 u116 116),(R u65 Z239 65)⟩,⟨Z1181,Z4855,Z1181,Z1181⟩,⟨Z2130,Z5827,Z2130,Z2130⟩,⟨(R u113 Z2953 113),(R Z6568 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4176,Z7583,(R u76 Z496 76)⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6020 u116 116),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3195,Z6675,Z3195,Z3195⟩⟩,⟨⟨Z703,Z4490,Z7714,Z703⟩,⟨(R Z1548 u90 90),Z5415,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6212,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,(R Z6880 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7198,(R u1 Z43 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4718,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2001,Z5737,Z2001,Z2001⟩,⟨(R Z2750 u118 118),(R Z6482 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u70 Z294 70),Z3885,Z7346,(R u70 Z294 70)⟩,⟨Z1277,Z4885,Z1277,Z1277⟩,⟨Z2148,Z5852,Z2148,Z2148⟩,⟨(R u63 Z3025 63),(R Z6600 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4275 u36 36) u100 100),(R (R Z7632 u118 118) u122 122),(R u79 Z557 79)⟩,⟨Z1452,Z5320,Z1452,Z1452⟩,⟨Z2315,Z6126,Z2315,Z2315⟩,⟨(R u63 Z3247 63),(R (R Z6702 u116 116) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4538,Z7736,(R u15 Z734 15)⟩,⟨Z1645,(R (R Z5469 u36 36) u100 100),Z1645,Z1645⟩,⟨Z2503,Z6242,Z2503,Z2503⟩,⟨Z3489,Z7057,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,Z7238,(R u1 Z103 1)⟩,⟨Z1071,Z4788,Z1071,Z1071⟩,⟨Z2040,(R (R Z5764 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u127 Z2840 127),(R Z6522 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z4018,Z7412,Z349⟩,⟨(R u26 Z1298 26),Z5085,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2173,Z5871,Z2173,Z2173⟩,⟨Z3086,(R Z6628 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4332 u36 36) u100 100),(R Z7666 u122 122),(R u76 Z612 76)⟩,⟨Z1499,Z5366,Z1499,Z1499⟩,⟨Z2358,Z6152,Z2358,Z2358⟩,⟨Z3264,Z6753,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4576 u36 36) u100 100),(R (R Z7768 u118 118) u122 122),(R u79 Z754 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5605,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2530 113),Z6298,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3547,Z7108,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3799,(R Z7256 u122 122),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u70 Z1110 70),(R (R Z4828 u36 36) u100 100),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2084,(R (R Z5780 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u24 Z2874 24),Z6546,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4126,(R Z7471 u116 116),(R u65 Z434 65)⟩,⟨Z1356,Z5146,Z1356,Z1356⟩,⟨Z2209,Z5982,Z2209,Z2209⟩,⟨(R u63 Z3126 63),(R Z6651 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4444,(R (R Z7687 u118 118) u122 122),(R u79 Z647 79)⟩,⟨Z1515,Z5397,Z1515,Z1515⟩,⟨(R u102 Z2385 102),Z6182,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3296 127),Z6831,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4640,(R Z7814 u122 122),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),Z5661,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2547 49),(R Z6348 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3615,(R Z7126 u118 118),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7136 u122 122),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4652,(R Z7826 u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5671 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2577 113),Z6412,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3814,Z7267,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u24 Z1133 24),Z4838,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2107,(R (R Z5785 u36 36) u100 100),Z2107,Z2107⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6554,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4144,(R Z7482 u122 122),(R u65 Z449 65)⟩,⟨Z1367,(R (R Z5153 u36 36) u100 100),Z1367,Z1367⟩,⟨Z2236,Z5991,Z2236,Z2236⟩,⟨(R u127 Z3151 127),Z6659,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R Z7694 u116 116),(R u79 Z659 79)⟩,⟨Z1520,Z5402,Z1520,Z1520⟩,⟨(R u102 Z2391 102),Z6192,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3317,(R Z6837 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R (R Z7171 u116 116) u122 122),(R u65 Z27 65)⟩,⟨(R u84 Z949 84),Z4690,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 (R u70 Z1963 70) 102),(R (R Z5716 u36 36) u100 100),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6455,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3868,(R (R Z7290 u116 116) u118 118),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u24 Z1191 24),(R (R Z4861 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2136,Z5838,Z2136,Z2136⟩,⟨Z2966,Z6580,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z524 15),Z4184,(R Z7596 u122 122),(R u15 Z524 15)⟩,⟨(R u84 Z1425 84),Z5186,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u76 Z2278 76),(R Z6028 u122 122),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3200,(R Z6683 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z710,Z4502,(R Z7722 u122 122),Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5451,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2466,Z6219,Z2466,Z2466⟩,⟨Z3420,Z7042,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,Z7218,(R u65 Z64 65)⟩,⟨Z1023,Z4726,Z1023,Z1023⟩,⟨Z2010,Z5745,Z2010,Z2010⟩,⟨Z2775,(R Z6490 u122 122),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z318 15),Z3980,Z7356,(R u15 Z318 15)⟩,⟨(R Z1286 u90 90),Z4890,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2153,Z5857,Z2153,Z2153⟩,⟨(R u127 Z3050 127),Z6608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4298,Z7639,(R u76 Z600 76)⟩,⟨Z1470,(R (R Z5342 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2342,Z6135,Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R (R Z6708 u116 116) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4547,(R Z7747 u122 122),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),Z5491,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2514 49),Z6256,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,Z7071,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7243,(R u65 Z118 65)⟩,⟨(R u24 Z1077 24),Z4796,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z2058 102),(R (R Z5769 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2850 127),(R Z6530 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 Z380 70),Z4028,(R Z7432 u118 118),(R u70 Z380 70)⟩,⟨(R u26 Z1303 26),Z5100,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2184,(R Z5942 u116 116),Z2184,Z2184⟩,⟨Z3093,Z6638,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z617 76),Z4356,(R Z7672 u122 122),(R u76 Z617 76)⟩,⟨Z1504,Z5372,Z1504,Z1504⟩,⟨(R Z2369 u38 38),(R Z6160 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3269 63),Z6768,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4588 u36 36) u100 100),Z7782,(R u15 Z762 15)⟩,⟨(R u102 Z1755 102),(R (R Z5615 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2535 113),Z6310,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3574,Z7113,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7151 u122 122),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4660,(R (R Z7832 u118 118) u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z5694,Z1897,Z1897⟩,⟨(R u49 Z2598 49),Z6422,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3830,Z7274,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1168,Z4845,Z1168,Z1168⟩,⟨Z2112,Z5817,Z2112,Z2112⟩,⟨Z2912,(R Z6559 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z459,Z4160,Z7567,Z459⟩,⟨Z1381,Z5169,Z1381,Z1381⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z6667 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,Z4470,Z7700,Z690⟩,⟨Z1535,Z5408,Z1535,Z1535⟩,⟨Z2397,Z6198,Z2397,Z2397⟩,⟨Z3324,(R Z6860 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7181,(R u65 Z31 65)⟩,⟨(R u84 Z953 84),Z4700,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,⟨(R u49 Z2706 49),Z6467,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3876,(R Z7305 u118 118),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1198 24),(R (R Z4865 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2141,Z5844,Z2141,Z2141⟩,⟨Z2977,(R Z6590 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4262,(R Z7615 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u84 Z1429 84),Z5190,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u76 Z2287 76),Z6106,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6688 u122 122),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z716,Z4512,(R Z7726 u122 122),Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5458,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2477,(R Z6224 u116 116),Z2477,Z2477⟩,⟨Z3456,Z7047,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3739,(R Z7226 u122 122),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1051,Z4757,Z1051,Z1051⟩,⟨Z2025,Z5749,Z2025,Z2025⟩,⟨(R Z2779 u38 38),Z6500,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3998,(R Z7381 u118 118),(R u79 Z334 79)⟩,⟨(R u26 Z1291 26),Z4897,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2159,Z5863,Z2159,Z2159⟩,⟨(R u127 Z3061 127),(R Z6618 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4306,Z7646,(R u76 Z604 76)⟩,⟨Z1480,(R (R Z5353 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2347,Z6143,Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z6731,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4564 u36 36) u100 100),Z7754,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5506,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2522 49),Z6272,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3517,Z7097,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R Z7247 u122 122),(R u65 Z129 65)⟩,⟨Z1085,(R (R Z4803 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2066,(R (R Z5773 u36 36) u100 100),Z2066,Z2066⟩,⟨Z2860,Z6536,Z2860,Z2860⟩⟩,⟨⟨(R u70 Z394 70),Z4036,Z7440,(R u70 Z394 70)⟩,⟨(R u26 Z1307 26),Z5127,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2188 u122 122),Z5962,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6643 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4422,(R Z7679 u116 116),(R u15 Z621 15)⟩,⟨Z1508,(R (R Z5377 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u102 Z2376 102),(R Z6166 u122 122),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3273 63),(R Z6791 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4628,(R Z7793 u122 122),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1786 u36 36),Z5639,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2540 113),(R Z6338 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3589,(R Z7117 u122 122),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7157 u122 122),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z4669,(R (R Z7842 u118 118) u122 122),(R u84 Z902 84)⟩,⟨Z1912,Z5706,Z1912,Z1912⟩,⟨(R u113 Z2633 113),(R Z6438 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7278,(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),Z4852,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,Z5823,Z2119,Z2119⟩,⟨(R u49 Z2932 49),(R Z6564 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4168,(R Z7575 u116 116),(R Z481 u12 12)⟩,⟨Z1390,Z5176,Z1390,Z1390⟩,⟨Z2248,Z6016,Z2248,Z2248⟩,⟨Z3177,(R Z6671 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R Z695 u6 6),Z4484,Z7707,(R Z695 u6 6)⟩,⟨Z1542,Z5412,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6206,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,(R Z6868 u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,Z7191,(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z4710,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1984,Z5734,Z1984,Z1984⟩,⟨(R u113 Z2739 113),Z6476,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u70 Z290 70),Z3881,Z7338,(R u70 Z290 70)⟩,⟨(R u26 Z1236 26),Z4880,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2145,Z5849,Z2145,Z2145⟩,⟨Z2986,(R Z6596 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z4270,(R Z7629 u122 122),(R u79 Z551 79)⟩,⟨(R u76 Z1439 76),Z5315,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2303,Z6120,Z2303,Z2303⟩,⟨(R u63 Z3237 63),(R Z6696 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4516 u36 36) u100 100),(R (R Z7730 u116 116) u118 118),(R u15 Z727 15)⟩,⟨(R u24 Z1617 24),(R (R Z5466 u36 36) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2498,(R Z6230 u122 122),Z2498,Z2498⟩,⟨Z3465,(R Z7051 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3745,(R Z7235 u116 116),Z88⟩,⟨Z1063,Z4767,Z1063,Z1063⟩,⟨Z2030,(R (R Z5761 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u63 Z2826 63),Z6514,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4008,(R Z7394 u122 122),(R u79 Z343 79)⟩,⟨(R u26 Z1295 26),Z4902,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2167,Z5867,Z2167,Z2167⟩,⟨Z3082,(R Z6623 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z608 76),Z4320,Z7653,(R u76 Z608 76)⟩,⟨Z1495,Z5362,Z1495,Z1495⟩,⟨Z2352,Z6148,Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R Z6746 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4572 u36 36) u100 100),(R Z7762 u122 122),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5601,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6288 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3525,(R Z7104 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3794,Z7253,(R (R Z163 u12 12) u36 36)⟩,⟨Z1094,Z4811,Z1094,Z1094⟩,⟨Z2076,(R (R Z5777 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2870,Z6542,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z415 1),Z4044,(R Z7451 u118 118),(R u1 Z415 1)⟩,⟨Z1341,Z5137,Z1341,Z1341⟩,⟨Z2198,Z5970,Z2198,Z2198⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6648 u118 118),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4438,(R Z7684 u122 122),(R u15 Z634 15)⟩,⟨(R u26 Z1512 26),(R (R Z5381 u36 36) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2381,Z6172,Z2381,Z2381⟩,⟨(R u127 Z3293 127),Z6824,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4636,Z7804,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1808,Z5657,Z1808,Z1808⟩,⟨(R u49 Z2544 49),(R Z6343 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3596,Z7123,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7165 u118 118),(R u65 Z23 65)⟩,⟨Z917,Z4680,(R (R Z7850 u116 116) u122 122),Z917⟩,⟨(R u102 (R u70 Z1954 70) 102),(R (R Z5712 u36 36) u100 100),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R Z2645 u116 116),(R Z6447 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u70 Z275 70),Z3861,(R Z7285 u118 118),(R u70 Z275 70)⟩,⟨(R u24 Z1184 24),Z4856,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2131,Z5831,Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6570,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4178,(R Z7586 u118 118),(R u76 Z498 76)⟩,⟨(R u26 Z1395 26),Z5181,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6022 u118 118),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3196,(R Z6678 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z704,Z4492,(R Z7715 u116 116),Z704⟩,⟨(R Z1549 u90 90),Z5416,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6214,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3395,(R (R Z6881 u116 116) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R Z7200 u118 118),(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z4720,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z2002,Z5738,Z2002,Z2002⟩,⟨Z2755,(R Z6484 u116 116),Z2755,Z2755⟩⟩,⟨⟨Z300,Z3886,Z7349,Z300⟩,⟨Z1280,Z4886,Z1280,Z1280⟩,⟨Z2149,Z5853,Z2149,Z2149⟩,⟨(R u63 Z3036 63),Z6602,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4276 u36 36) u100 100),Z7633,(R u76 Z593 76)⟩,⟨Z1464,Z5324,Z1464,Z1464⟩,⟨Z2318,Z6128,Z2318,Z2318⟩,⟨(R u127 Z3248 127),(R (R Z6703 u116 116) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4539,Z7737,(R u15 Z735 15)⟩,⟨Z1648,(R (R Z5470 u36 36) u100 100),Z1648,Z1648⟩,⟨Z2504,Z6244,Z2504,Z2504⟩,⟨Z3491,Z7058,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7239,(R u1 Z104 1)⟩,⟨Z1072,(R (R Z4789 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2050,(R (R Z5765 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u127 Z2841 127),(R Z6524 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z4020,(R Z7422 u122 122),Z353⟩,⟨(R u26 Z1299 26),Z5086,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2175,Z5872,Z2175,Z2175⟩,⟨Z3087,Z6632,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z613 76),Z4340,Z7667,(R u76 Z613 76)⟩,⟨Z1500,Z5367,Z1500,Z1500⟩,⟨Z2360,Z6155,Z2360,Z2360⟩,⟨(R u63 Z3265 63),Z6759,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4578 u36 36) u100 100),(R Z7773 u116 116),(R u79 Z755 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5606,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2531 113),Z6302,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3563,Z7109,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3800,Z7261,(R u76 Z172 76)⟩,⟨(R u70 Z1119 70),Z4832,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2095,(R (R Z5781 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u24 Z2875 24),Z6547,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4128,(R Z7472 u118 118),(R u65 Z437 65)⟩,⟨Z1362,Z5147,Z1362,Z1362⟩,⟨Z2212,Z5984,Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R Z6652 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4448,Z7689,(R u79 Z648 79)⟩,⟨Z1516,Z5398,Z1516,Z1516⟩,⟨Z2386,Z6184,Z2386,Z2386⟩,⟨(R u127 Z3297 127),Z6832,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4644,(R (R Z7817 u118 118) u122 122),(R u79 Z793 79)⟩,⟨(R Z1815 u100 100),(R (R Z5665 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2548 49),Z6402,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3616,(R Z7127 u122 122),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R Z7143 u118 118),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4654,(R Z7828 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),Z5684,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),Z6414,(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3816,Z7268,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u24 Z1135 24),(R (R Z4839 u36 36) u100 100),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2108,(R (R Z5786 u36 36) u100 100),Z2108,Z2108⟩,⟨(R (R Z2909 u88 88) u118 118),Z6555,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R Z7485 u122 122),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5154 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2237,Z5992,Z2237,Z2237⟩,⟨(R u127 Z3152 127),Z6660,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4464,(R Z7695 u118 118),(R u79 Z660 79)⟩,⟨Z1528,Z5404,Z1528,Z1528⟩,⟨(R u102 Z2392 102),Z6194,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3318,(R Z6838 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R (R Z7172 u118 118) u122 122),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),Z4692,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z5725,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6456,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3873,(R (R Z7291 u116 116) u122 122),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1192 24),(R (R Z4862 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2138,Z5839,Z2138,Z2138⟩,⟨(R u26 Z2969 26),Z6584,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u15 Z529 15),Z4186,(R Z7604 u122 122),(R u15 Z529 15)⟩,⟨(R u76 Z1426 76),Z5187,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2280,Z6102,Z2280,Z2280⟩,⟨Z3201,(R Z6684 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u70 Z711 70),Z4504,Z7723,(R u70 Z711 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5454 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2467,Z6220,Z2467,Z2467⟩,⟨Z3451,Z7043,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3732,Z7220,(R u65 Z65 65)⟩,⟨Z1025,Z4728,Z1025,Z1025⟩,⟨Z2015,Z5746,Z2015,Z2015⟩,⟨(R Z2776 u38 38),(R Z6492 u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3986,(R Z7360 u118 118),(R u15 Z320 15)⟩,⟨Z1287,Z4892,Z1287,Z1287⟩,⟨Z2154,Z5858,Z2154,Z2154⟩,⟨(R u127 Z3051 127),Z6611,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4300,(R Z7640 u116 116),(R u76 Z601 76)⟩,⟨Z1471,Z5345,Z1471,Z1471⟩,⟨Z2343,Z6136,Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R (R Z6710 u118 118) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4550,(R Z7751 u116 116),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),Z5500,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2515 49),Z6260,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3500,(R Z7081 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7244,(R u65 Z126 65)⟩,⟨(R u24 Z1078 24),Z4797,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2059 102),(R (R Z5770 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2852 127),(R Z6532 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z383 70),Z4030,Z7434,(R u70 Z383 70)⟩,⟨(R u26 Z1304 26),Z5101,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2185 u122 122),Z5958,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3094,Z6639,Z3094,Z3094⟩⟩,⟨⟨Z618,Z4360,Z7673,Z618⟩,⟨(R u26 Z1505 26),(R (R Z5374 u36 36) u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2370 u38 38),(R Z6162 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3270 63),(R Z6777 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4622,Z7783,(R u15 Z766 15)⟩,⟨(R u102 Z1757 102),(R (R Z5616 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2536 113),Z6314,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,Z7114,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7153,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4662,Z7833,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1899 102),Z5702,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2608 49),Z6424,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3837,(R Z7275 u116 116),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1171,Z4846,Z1171,Z1171⟩,⟨Z2113,Z5818,Z2113,Z2113⟩,⟨(R u49 Z2920 49),(R Z6560 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z465 26),Z4162,Z7569,(R u26 Z465 26)⟩,⟨Z1382,Z5170,Z1382,Z1382⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R Z6668 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4474 u36 36) u100 100),(R Z7702 u116 116),(R Z692 u6 6)⟩,⟨Z1536,Z5409,Z1536,Z1536⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨Z3326,(R Z6861 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z7183,(R u65 Z32 65)⟩,⟨Z960,Z4704,Z960,Z960⟩,⟨Z1978,Z5730,Z1978,Z1978⟩,⟨(R u49 Z2707 49),Z6468,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u70 Z287 70),Z3878,Z7321,(R u70 Z287 70)⟩,⟨(R u24 Z1202 24),(R (R Z4866 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2142,Z5845,Z2142,Z2142⟩,⟨(R u26 Z2978 26),(R Z6592 u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4264,(R Z7616 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1430 76),Z5191,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2289 u100 100),Z6108,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3227 u118 118),(R Z6691 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4513 u36 36) u100 100),(R Z7727 u116 116),(R u70 Z717 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5461,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2478,(R Z6226 u118 118),Z2478,Z2478⟩,⟨Z3458,Z7048,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7227,(R u65 Z69 65)⟩,⟨Z1052,(R (R Z4758 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2027,Z5750,Z2027,Z2027⟩,⟨Z2806,Z6504,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z4002,(R Z7382 u122 122),(R u79 Z335 79)⟩,⟨(R u26 Z1292 26),Z4899,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2163,Z5864,Z2163,Z2163⟩,⟨(R u127 Z3062 127),(R Z6619 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4308,Z7647,(R u76 Z605 76)⟩,⟨Z1481,Z5356,Z1481,Z1481⟩,⟨Z2348,Z6144,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6735,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4565 u36 36) u100 100),Z7755,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5507,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6276,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3519,Z7098,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,Z7248,(R u65 Z130 65)⟩,⟨(R u24 Z1087 24),Z4806,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z2070 102),(R (R Z5774 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u24 Z2863 24),Z6538,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z404 u88 88),Z4038,(R Z7441 u116 116),(R Z404 u88 88)⟩,⟨(R u26 Z1308 26),(R (R Z5128 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2189,Z5963,Z2189,Z2189⟩,⟨(R Z3120 u122 122),(R Z6644 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4424,(R Z7680 u118 118),(R u15 Z622 15)⟩,⟨Z1509,(R (R Z5378 u36 36) u100 100),Z1509,Z1509⟩,⟨Z2377,(R Z6167 u122 122),Z2377,Z2377⟩,⟨(R u63 Z3274 63),(R Z6816 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4630,(R (R Z7796 u118 118) u122 122),(R u79 Z786 79)⟩,⟨(R Z1787 u36 36),Z5647,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2541,(R Z6339 u116 116),Z2541,Z2541⟩,⟨Z3591,Z7118,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7158,(R u65 Z20 65)⟩,⟨(R u84 Z903 84),Z4670,(R Z7844 u118 118),(R u84 Z903 84)⟩,⟨Z1923,(R (R Z5709 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2634 113),(R Z6440 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,Z7279,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),Z4853,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,Z5824,Z2121,Z2121⟩,⟨Z2935,(R Z6566 u122 122),Z2935,Z2935⟩⟩,⟨⟨(R u76 Z486 76),Z4170,(R Z7577 u122 122),(R u76 Z486 76)⟩,⟨Z1392,Z5177,Z1392,Z1392⟩,⟨Z2254,(R Z6018 u116 116),Z2254,Z2254⟩,⟨Z3184,(R Z6672 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R Z697 u6 6),Z4486,(R Z7711 u122 122),(R Z697 u6 6)⟩,⟨Z1546,Z5413,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6207,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R Z6873 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3701,Z7195,(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z4712,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1989,Z5735,Z1989,Z1989⟩,⟨(R u113 Z2744 113),Z6479,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3882,Z7343,(R u102 (R u70 Z291 70) 102)⟩,⟨Z1273,Z4881,Z1273,Z1273⟩,⟨Z2146,Z5850,Z2146,Z2146⟩,⟨Z3018,(R Z6598 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4272,(R (R Z7630 u116 116) u118 118),(R u79 Z555 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5316,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2304,Z6123,Z2304,Z2304⟩,⟨(R u63 Z3238 63),(R Z6697 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4528,(R (R Z7731 u116 116) u122 122),(R u15 Z731 15)⟩,⟨Z1629,(R (R Z5467 u36 36) u100 100),Z1629,Z1629⟩,⟨Z2501,(R Z6231 u122 122),Z2501,Z2501⟩,⟨Z3467,(R Z7052 u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R Z7236 u118 118),(R u1 Z91 1)⟩,⟨Z1069,Z4784,Z1069,Z1069⟩,⟨Z2038,(R (R Z5762 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u127 Z2834 127),Z6516,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4010 u36 36) u100 100),(R (R Z7395 u116 116) u118 118),(R u79 Z344 79)⟩,⟨(R u26 Z1296 26),Z5077,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2169,Z5868,Z2169,Z2169⟩,⟨Z3083,(R Z6624 u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z610 76),Z4324,Z7655,(R u76 Z610 76)⟩,⟨Z1496,(R (R Z5363 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2354,Z6150,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z6747 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4573 u36 36) u100 100),(R Z7765 u122 122),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5602,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6290 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3536,(R Z7106 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3795,(R Z7254 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨Z1107,Z4812,Z1107,Z1107⟩,⟨(R Z2081 u100 100),(R (R Z5778 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2871,Z6543,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z421 1),Z4046,(R Z7458 u116 116),(R u1 Z421 1)⟩,⟨Z1343,(R (R Z5138 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2203,Z5978,Z2203,Z2203⟩,⟨Z3124,(R Z6649 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),Z4440,(R (R Z7685 u116 116) u118 118),(R u79 Z645 79)⟩,⟨(R u26 Z1513 26),Z5394,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u102 Z2382 102),Z6174,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3294 127),(R Z6826 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4637,(R Z7807 u122 122),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1812 u100 100),Z5659,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2545 49),(R Z6344 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3613,Z7124,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R Z7166 u122 122),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z4682,(R (R Z7851 u118 118) u122 122),(R Z940 u20 20)⟩,⟨(R u102 Z1955 102),(R (R Z5713 u36 36) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2668 u36 36),(R Z6448 u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u70 Z276 70),Z3863,(R Z7286 u122 122),(R u70 Z276 70)⟩,⟨(R u24 Z1185 24),Z4857,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2133,Z5833,Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6571,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4180,(R Z7587 u122 122),(R u76 Z500 76)⟩,⟨(R u26 Z1398 26),Z5183,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2271,(R Z6023 u118 118),Z2271,Z2271⟩,⟨Z3197,(R Z6679 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u70 Z705 70),Z4494,(R Z7716 u118 118),(R u70 Z705 70)⟩,⟨(R Z1551 u90 90),Z5417,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6215,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R (R Z6883 u118 118) u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7215,(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z4721,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z2003,Z5739,Z2003,Z2003⟩,⟨Z2764,(R Z6486 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z308 15),Z3951,(R Z7350 u116 116),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),Z4887,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2150,Z5854,Z2150,Z2150⟩,⟨(R u63 Z3037 63),Z6603,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4288,Z7634,(R u76 Z594 76)⟩,⟨Z1465,Z5325,Z1465,Z1465⟩,⟨Z2319,Z6130,Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R (R Z6704 u116 116) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4542,(R Z7740 u122 122),(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),(R (R Z5471 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2505,Z6248,Z2505,Z2505⟩,⟨Z3493,Z7062,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7240,(R u65 Z115 65)⟩,⟨Z1074,Z4791,Z1074,Z1074⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5766 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R Z6526 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4022,Z7423,(R u24 Z372 24)⟩,⟨(R u26 Z1300 26),Z5087,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2177,Z5886,Z2177,Z2177⟩,⟨Z3088,Z6634,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z614 76),Z4344,Z7668,(R u76 Z614 76)⟩,⟨(R u26 Z1501 26),Z5368,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2361,Z6156,Z2361,Z2361⟩,⟨(R u63 Z3266 63),Z6760,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4580 u36 36) u100 100),(R Z7774 u118 118),(R u79 Z757 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5610 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2532 113),Z6304,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3564,Z7110,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3810,(R Z7263 u118 118),(R u84 Z173 84)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4834,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2096,(R (R Z5782 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u24 Z2878 24),Z6548,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R Z7473 u122 122),(R u65 Z440 65)⟩,⟨Z1363,(R (R Z5149 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2214,Z5986,Z2214,Z2214⟩,⟨(R u63 Z3128 63),Z6654,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4452,Z7690,(R u79 Z656 79)⟩,⟨(R u26 Z1517 26),Z5399,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2387,Z6186,Z2387,Z2387⟩,⟨(R u127 Z3298 127),Z6834,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4646,(R Z7822 u122 122),(R u79 Z794 79)⟩,⟨Z1817,(R (R Z5668 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z6404,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3618,Z7131,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30710 ok30710)
