import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s35983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 765703199876530214) (lf 57349)) (node (lf 8191210140627507527822) (lf 107214061338670) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973352519) (lf 837761895305265192) (lf 5973352519) (lf 5973352519)) (node (lf 1117024664621465828) (lf 15570821224) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11342585993) (lf 3227973) (lf 13556596804) (lf 11342585993)) (node (lf 31338833158153) (lf 981897979403911246) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192783) (lf 819750795330633774) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 81372987424776) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 3391869) (lf 945866977925742660) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 8855193839290336739344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401685) (lf 963875879816708160) (lf 5973401685) (lf 5973401685)) (node (lf 16712130743) (lf 97865930522636) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 878307490923020316) (lf 1269787) (lf 1269787)) (node (lf 16845856947) (lf 7895981168451274506268) (lf 16845856947) (lf 16845856947)) (node (lf 942183) (lf 1062924286098661384) (lf 942183) (lf 942183)) (node (lf 17249050845) (lf 9002983966861419020308) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1204363) (lf 3522847) (lf 945847186716393510) (lf 1204363)) (node (lf 319523) (lf 864791194952532022) (lf 319523) (lf 319523)) (node (lf 12101532535098593296452) (lf 981877083783987240) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16846250187) (lf 120959097602104) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3227987) (lf 14093533264) (lf 7453250302387237781643)) (node (lf 32438747504683) (lf 131948912214051) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 9150512897748741242926) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507124990184) (lf 115457848393736) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10134659219) (lf 105564055560256) (lf 1044956066809086020) (lf 10134659219)) (node (lf 16308920467) (lf 8855220860888101011472) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357961242) (lf 117654187327572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445145505848) (lf 1062926485121794060) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 774711505823563816) (lf 1286173) (lf 1286173)) (node (lf 1581213) (lf 864776895999770652) (lf 1581213) (lf 1581213)) (node (lf 1990819) (lf 81370236354580) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 11006312484) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 8117369126630537445418) (lf 9463472261)) (node (lf 15369314469) (lf 878307492936286266) (lf 15369314469) (lf 15369314469)) (node (lf 129207314800843) (lf 783720898799976492) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 134155384815684) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988677) (lf 3440993) (lf 129757136912476) (lf 11610988677)) (node (lf 8633913991695816810658) (lf 1080983768276009050) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51133264076869) (lf 7600923349557583544374) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315731) (lf 7748524298456525225992) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039678521843716) (lf 837759150552727568) (lf 9002983994349209714758) (lf 1243039678521843716)) (node (lf 1499191) (lf 9298086833846011674640) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 9298276023513268551766) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 9932570644) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805813389) (lf 1116985077504344104) (lf 10805813389) (lf 10805813389)) (node (lf 1564855) (lf 9150566931048665137180) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1004411579561197604) (lf 16443613413) (lf 16443613413)) (node (lf 8658067569) (lf 990882084149461028) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 118759201898546) (lf 13355835527)) (node (lf 127005875314855) (lf 107215269298240) (lf 127005875314855) (lf 127005875314855)) (node (lf 43435743043599) (lf 927836087681400876) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211051) (lf 990907379560972370) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3482023) (lf 8560280139982768406578) (lf 13892722831)) (node (lf 130303739125901) (lf 1135043458626453624) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151126) (lf 864793389479493690) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549875) (lf 7305649320498383061004) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 1116982327450206224) (lf 9003002015344788996178) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 6346436651858344083484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 738665112055087112) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 945837291111743508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778263) (lf 107213927219244) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 8855211866882985787432) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1564728) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 8707755005684329529380) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 11140530214) (lf 155655)) (node (lf 6509830173) (lf 95668451147822) (lf 6509830173) (lf 6509830173)) (node (lf 5973270537) (lf 7600923341861002149928) (lf 5973270537) (lf 5973270537)) (node (lf 1117024664621465768) (lf 16376127604) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5033271307) (lf 3424585) (lf 14764703812) (lf 5033271307)) (node (lf 10920940896786378424328) (lf 1080977171206242382) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 6510223377) (lf 837765194645454894) (lf 6510223377) (lf 6510223377)) (node (lf 70926084186217) (lf 7305649318299359805448) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 79724123619464) (lf 3539325) (lf 118753162035268) (lf 79724123619464)) (node (lf 1466419) (lf 6715389541134645952528) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 1080969471202164800) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 9395896332) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644171) (lf 107212853379100) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 9150359765465805717532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 12818939916) (lf 1925349) (lf 1925349)) (node (lf 16980484317) (lf 9003056024455457079316) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 97867943788586) (lf 7158066364012550996100)) (node (lf 1368227) (lf 107214598209590) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 1134999473396285480) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 108858027065412) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888517) (lf 3424597) (lf 15838576720) (lf 24740957888517)) (node (lf 58827831894059) (lf 136352529055828) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089988771729391762) (lf 1080959575597416494) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 129751499767816) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 136352529055779) (lf 1099005860212703300) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 9150404794865009737744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 1080983764853276756) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456473) (lf 8707908114877520871436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164982626875818004) (lf 837761900606865448) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16980123805) (lf 9150449837458353291292) (lf 16980123805) (lf 16980123805)) (node (lf 7852597349) (lf 945860935041040404) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 11006509092) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 8707755008982864412714) (lf 11074117765)) (node (lf 1368103) (lf 107214866645050) (lf 1368103) (lf 1368103)) (node (lf 15906463885) (lf 6863008545114027376684) (lf 15906463885) (lf 15906463885)) (node (lf 15906726061) (lf 1004418178912763974) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973579) (lf 3539297) (lf 134156257230956) (lf 1140973579)) (node (lf 1417261) (lf 1135026965952036954) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 927841584434233398) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 9002902895471056437256) (lf 2007157) (lf 2007157))) (node (node (lf 1286293) (lf 927831143100301328) (lf 990902974870585418) (lf 1286293)) (node (lf 30239992635415) (lf 1080943082922999824) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 9298239996915272777818) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 115458653700116) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572181645) (lf 783720904101576748) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441222253865320504) (lf 1134992876326617116) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047274567) (lf 1062939679261450276) (lf 7047274567) (lf 7047274567)) (node (lf 8658034785) (lf 891802890871013412) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 134152364916786) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 981891934036115520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929432590) (lf 1080958476085788716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960527) (lf 990910678095855704) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706439) (lf 3277173) (lf 108857020432440) (lf 13892706439)) (node (lf 15906218125) (lf 7084252365015470014480) (lf 15906218125) (lf 15906218125)) (node (lf 119311441748119) (lf 963872581281824826) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 9002749775282748817420) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563860629) (lf 756694358065217564) (lf 9003074078436385194076) (lf 14563860629)) (node (lf 66524816023593) (lf 7084306414808068325404) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 74773166489608) (lf 778319) (lf 778319)) (node (lf 14020102025499227553884) (lf 1062930883168206868) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1319063) (lf 1116987276527599660) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 7600842277067709333544) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 1826884) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293443) (lf 1062939679261327396) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 115459861659686) (lf 1138821)) (node (lf 1319069) (lf 1080959575597277230) (lf 1319069) (lf 1319069)) (node (lf 5436383241) (lf 8855301938875533361192) (lf 5436383241) (lf 5436383241)) (node (lf 7315742763) (lf 122607492431922) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3293515) (lf 13288210502) (lf 10403029131)) (node (lf 128104447385737) (lf 1135020368882270286) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033618231379) (lf 7600923345159537033262) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577312605488510992464) (lf 91268592222216) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 3441023) (lf 134148203872324) (lf 1204243)) (node (lf 11289920815357227327522) (lf 774698307187736592) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16711885015) (lf 113256140800078) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077785) (lf 127552744914956) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550643867) (lf 89620667432988) (lf 12550643867) (lf 12550643867)) (node (lf 16980123835) (lf 783712102706954268) (lf 16980123835) (lf 16980123835)) (node (lf 1925351) (lf 972854491702034444) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 6567806592340562624548) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 11409162282) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 100066497658934) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175328513094792527882) (lf 1080956277062631464) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 115455096930372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940491) (lf 3473751) (lf 127557442535506) (lf 9731940491)) (node (lf 102816082665643) (lf 117658683703382) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933972369477) (lf 981880382721572910) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986896947) (lf 8117369107938839773192) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161436819) (lf 756694357259911184) (lf 945864778902536262) (lf 14161436819)) (node (lf 12013838485) (lf 864770299735310352) (lf 12013838485) (lf 12013838485)) (node (lf 120410684874907) (lf 138546787385428) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185305) (lf 7969732111551181389844) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86322065875085) (lf 92369916166184) (lf 86322065875085) (lf 86322065875085)) (node (lf 16979959965) (lf 981870486714220572) (lf 16979959965) (lf 16979959965)) (node (lf 7315693637) (lf 1044940126843371540) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 127554355527716) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 9002956957358282653738) (lf 2617319431)) (node (lf 56628540203047) (lf 1080966176089964602) (lf 56628540203047) (lf 56628540203047)) (node (lf 15839346828) (lf 8855256905078282829868) (lf 15839346828) (lf 15839346828)) (node (lf 16980517101) (lf 1044943972181205062) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154239499) (lf 3178861) (lf 945853783786160178) (lf 3154239499)) (node (lf 59926403915789) (lf 136352529055840) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045589) (lf 1080963973643927606) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 1062924286098538504) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838659591) (lf 963859940119330832) (lf 1098993765584617552) (lf 5838659591)) (node (lf 93696104730989123407855638) (lf 981863890047156240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 1135043453861691488) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 129752305074196) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 878304193461829676) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 6420241649148895789096) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 1044926379995160614) (lf 16040927463) (lf 16040927463)) (node (lf 8657838145) (lf 990882084149559332) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2751602697) (lf 3375425) (lf 655416) (lf 2751602697)) (node (lf 8486322024707295297670) (lf 1080971125838446656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 9150548925446248644652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 1044956072647655516) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 3375481) (lf 108857020432452) (lf 44531361882121)) (node (lf 11142112669538808283150) (lf 6346436645261274316816) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211661586583) (lf 927847082797678656) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 6567806579146423091212) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563844233) (lf 878296495806578716) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 9150341751067296202780) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 891787499385962504) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067180253) (lf 7748542319452104507412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269911) (lf 878301994572759086) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 6863008542915004121128) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032745) (lf 1564752) (lf 8121032745) (lf 8121032745)) (node (lf 3293449) (lf 9002983975657512042532) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 129753513033766) (lf 1138823)) (node (lf 1581217) (lf 1135002774548742190) (lf 1581217) (lf 1581217)) (node (lf 7047159889) (lf 927833888658145320) (lf 7047159889) (lf 7047159889)) (node (lf 15906726091) (lf 14965833784) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3457359) (lf 127556637229126) (lf 13624270987)) (node (lf 1044928033423917192) (lf 6443139107) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438020455122562727954) (lf 8855301942174068244526) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107241) (lf 9127362568) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570207763) (lf 89619861889040) (lf 1062964968028782660) (lf 5570207763)) (node (lf 12282388627) (lf 7084333429808762830864) (lf 12282388627) (lf 12282388627)) (node (lf 67626206978123) (lf 1080977167783559246) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943320) (lf 945832893065232396) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627467) (lf 1116999920441557020) (lf 12550627467) (lf 12550627467)) (node (lf 12550774941) (lf 9297942725255005323292) (lf 12550774941) (lf 12550774941)) (node (lf 1990891) (lf 9932890132) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 765702101975515172) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 127554758180906) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 1116999922186387510) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772278987) (lf 9298239969427482083368) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148749317144620) (lf 120952655151172) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731940485) (lf 3277149) (lf 127557845188696) (lf 9731940485)) (node (lf 102816082649227) (lf 1117010368419266646) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 9150666020136072118318) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 972852292208853000) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243008891726479364) (lf 783715955024183312) (lf 1062958370958999622) (lf 1243008891726479364)) (node (lf 2007205) (lf 8043708236831480463376) (lf 2007205) (lf 2007205)) (node (lf 9224371956933029609626) (lf 981902372954128470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315186392) (lf 747678906567671828) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 121506572230797) (lf 107213658783784) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 1134992876326518812) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 12819136548) (lf 6778560549) (lf 6778560549)) (node (lf 1958079) (lf 7748434241857140441124) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 11945836594) (lf 10134560903)) (node (lf 100617059377319) (lf 1135014320964337722) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 864785692898099244) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 972888576562495562) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 3375473) (lf 7969939293626715226162) (lf 5301985295)) (node (lf 95119232770189) (lf 1117024662070427760) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106587207) (lf 981884780768084022) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936101522781798484) (lf 6272631652368769122316) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1499287) (lf 89619862126608) (lf 1099005860212703312) (lf 1499287)) (node (lf 855784546461073558) (lf 1116971880478933008) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853149) (lf 115461539487826) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 990873288056438804) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 94568939421740) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 7600833269868454576168) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 93464864260138) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 891802891542118436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11342520455) (lf 3506497) (lf 15570108472) (lf 11342520455)) (node (lf 57727112241189) (lf 1135014321366990912) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 1116987273641721900) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 1062977062656868447) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 1044943972181000260) (lf 10035389073414974177288)) (node (lf 131403384971431) (lf 7084306408210998558736) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061472918) (lf 105559559405632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 765688907835981836) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757994446996) (lf 878301993364799516) (lf 118757994446996) (lf 118757994446996)) (node (lf 11585104751532957909018) (lf 6862963500321660567580) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106390194929471084095471648) (lf 1004418174752014344) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224719069) (lf 8117513229723985657876) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237135) (lf 878307492130979886) (lf 1237135) (lf 1237135)) (node (lf 5436399685) (lf 819747497601056808) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803301) (lf 14093639762) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 9003056033251550101540) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 8117333095634495160358) (lf 155653)) (node (lf 1318945) (lf 963877534318641198) (lf 1318945) (lf 1318945)) (node (lf 7047094343) (lf 837761896110571560) (lf 7047094343) (lf 7047094343)) (node (lf 9150666052579048063144) (lf 15571083368) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 756683911430455428) (lf 3260741) (lf 655428) (lf 756683911430455428)) (node (lf 57728185999397) (lf 981897981551394894) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412305) (lf 8855256906177794457646) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 666607516205088776) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 3416479) (lf 990902974870536260) (lf 88520417976457)) (node (lf 1071961176664260750) (lf 9150341744470226436112) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288983) (lf 981890278326222912) (lf 6510288983) (lf 6510288983)) (node (lf 16577880279) (lf 9395699724) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 927831143905607708) (lf 3959660571) (lf 3959660571)) (node (lf 12550758555) (lf 8043555121041219354652) (lf 12550758555) (lf 12550758555)) (node (lf 942187) (lf 1099000913752653832) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 8560280123490093989908) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335435) (lf 3178789) (lf 990883183661187110) (lf 1335435)) (node (lf 352291) (lf 878307492667850806) (lf 352291) (lf 352291)) (node (lf 12101532535098593296392) (lf 92365419872296) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16846250155) (lf 120952655151160) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3277139) (lf 14496235600) (lf 1155085)) (node (lf 32438613270539) (lf 131952334995540) (lf 32438613270539) (lf 32438613270539)) (node (lf 133605361344659) (lf 963865983540953134) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663541484) (lf 118756383326216) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403094675) (lf 13086916643) (lf 1062970465587003460) (lf 10403094675)) (node (lf 133603213631667) (lf 9297942718657935556624) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 1080981565829988436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955257345633878072) (lf 9002956940865608237068) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237020685) (lf 774711499381112872) (lf 51129237020685) (lf 51129237020685)) (node (lf 2072769) (lf 8043645193033766928412) (lf 2072769) (lf 2072769)) (node (lf 8929278100447367282850) (lf 891794096455729172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 11006410788) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 990885382684344362) (lf 10000343173)) (node (lf 11611185285) (lf 927843788759089210) (lf 11611185285) (lf 11611185285)) (node (lf 8634058124478159274122) (lf 783720899605282860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 909835982755938374) (lf 16175177963) (lf 16175177963))) (node (node (lf 11611119757) (lf 3473761) (lf 134155183489116) (lf 11611119757)) (node (lf 8633859947400709554314) (lf 1080983770423492698) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672078421) (lf 864791189650931766) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315699) (lf 7969885227341442498568) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 878304191582781456) (lf 9003002008747719229510) (lf 10537312403)) (node (lf 31339772796967) (lf 963849490866536464) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1080983764853325914) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255332443) (lf 9932668948) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506840682637) (lf 1116999921246863400) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 9298140883638609985564) (lf 1564847) (lf 1564847)) (node (lf 15906676901) (lf 105014366961700) (lf 15906676901) (lf 15906676901)) (node (lf 8658067553) (lf 1044925280483213348) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3309881) (lf 120958225186866) (lf 11208417415)) (node (lf 100617059360903) (lf 963875884313002048) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556239) (lf 8855364991469339918380) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584211047) (lf 990907373118521426) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3506545) (lf 115454224400440) (lf 11745222795)) (node (lf 11611185293) (lf 6198808649475800924176) (lf 11611185293) (lf 11611185293)) (node (lf 103367511432038939215052822) (lf 8855301948771138011194) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 738667310071709708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 1116999919636250640) (lf 9003056058540317540434) (lf 14429642887)) (node (lf 35737953558569) (lf 6420223628153316507676) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 1004392885984198664) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 972858889278619668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 516111) (lf 1080958476085461027) (lf 516111) (lf 516111)) (node (lf 5839118407) (lf 9150359772062875484200) (lf 5839118407) (lf 5839118407)) (node (lf 9076870068535266164902) (lf 1826872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 9002902910864219226148) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 11140628518) (lf 155659)) (node (lf 4362346513) (lf 107214061436974) (lf 4362346513) (lf 4362346513)) (node (lf 7047012361) (lf 864783493069537320) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621449384) (lf 16375513183) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 2885902347) (lf 3457353) (lf 15570108484) (lf 2885902347)) (node (lf 92919941079177) (lf 1080977173353726030) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 8855274920576303972398) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 8117306057544056471560) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87970662170764) (lf 3359103) (lf 120952453726276) (lf 87970662170764)) (node (lf 32439284424723) (lf 7084324422609508073488) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769429) (lf 1116998268757999680) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 115458116829196) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 6107389979) (lf 6107389979)) (node (lf 1581243) (lf 9297933718055750565916) (lf 1581243) (lf 1581243)) (node (lf 1990885) (lf 76972189843468) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 6272640672762163413028) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3309861) (lf 11408965674) (lf 1089541)) (node (lf 1400995) (lf 963870386754863158) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 963862685677174824) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 122608834625604) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652990688889487364) (lf 3359063) (lf 16375513168) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 138549404860500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970752647314) (lf 1116988373153251374) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986913395) (lf 134149546344456) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 138549404860483) (lf 1099008059235991620) (lf 14161207443)) (node (lf 1466533) (lf 7600923328666862616592) (lf 1466533) (lf 1466533)) (node (lf 138003542139083) (lf 1135026961187029076) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 90169885884436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10478164982626875817996) (lf 864783498371137576) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1417373) (lf 927827290783072284) (lf 1417373) (lf 1417373)) (node (lf 7047258181) (lf 945837291984273428) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 115459727441956) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 990885382684540970) (lf 11074183301)) (node (lf 30239724216359) (lf 981891933633462330) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611341) (lf 7084369473998944649260) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091621) (lf 972886377539240006) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973575) (lf 3162467) (lf 945853783786061874) (lf 1140973575)) (node (lf 24741897609229) (lf 131952334995552) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610133) (lf 927841585239539766) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867123) (lf 945830694042075144) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220741) (lf 927848735286345744) (lf 8117513259410799607882) (lf 1220741)) (node (lf 65424633258023) (lf 1116971880478834704) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057749) (lf 9298276025712291807322) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599027) (lf 118757188632596) (lf 16980599027) (lf 16980599027))) (node (node (lf 14832345237) (lf 783720897659125804) (lf 14832345237) (lf 14832345237)) (node (lf 11806492703664705568800) (lf 9150666010240467468316) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 765703202493775910) (lf 7047274535) (lf 7047274535)) (node (lf 8658034753) (lf 90165322743844) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3506491) (lf 557112) (lf 1122313)) (node (lf 8486322024707362447522) (lf 105564055797824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 1116987273641623596) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960495) (lf 990910671653404760) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892968591) (lf 3309941) (lf 990907372917112888) (lf 13892968591)) (node (lf 1062944631225090188) (lf 702640712344371216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415303) (lf 9150548933142830039098) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863588) (lf 6272640659568023879692) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14563860617) (lf 774704900767768604) (lf 14563860617) (lf 14563860617)) (node (lf 11511308769138242404392) (lf 756690504942682140) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827035) (lf 122604673761288) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 1098959680724041748) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319055) (lf 1116999921515298860) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 783718699776720936) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121098345) (lf 13289119814) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 8117513238520078680100) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 118758396592166) (lf 1204357)) (node (lf 10805813393) (lf 1080971124630487086) (lf 10805813393) (lf 10805813393)) (node (lf 7047159877) (lf 9150449844055423057960) (lf 7047159877) (lf 7047159877)) (node (lf 7181262891) (lf 1004411580500721714) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3342667) (lf 115462009143366) (lf 11476770955)) (node (lf 92919873962120) (lf 117660831105108) (lf 92919873962120) (lf 92919873962120)) (node (lf 63228026200147) (lf 864786791604420654) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577380161132323242064) (lf 93467615510536) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1543675923) (lf 3473791) (lf 972892974139195460) (lf 1543675923)) (node (lf 11289920813158002606098) (lf 8855211853688846254096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16644776150) (lf 1080977167783460942) (lf 16644776150) (lf 16644776150)) (node (lf 66528306077753) (lf 129751768203276) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 107212853477404) (lf 14698127515) (lf 14698127515)) (node (lf 1532077) (lf 783712103512260636) (lf 1532077) (lf 1532077)) (node (lf 1990887) (lf 1044912086343999500) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 765702100364902436) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 115460130095146) (lf 4630585349)) (node (lf 10773348923201055662114) (lf 107214598307894) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12175328519691862294538) (lf 1116985074618466344) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68726792429613) (lf 122609640030276) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10537246859) (lf 3359067) (lf 129756465823826) (lf 10537246859)) (node (lf 96218878664843) (lf 117660831187030) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327403610195) (lf 1080959575597514798) (lf 64327403610195) (lf 64327403610195)) (node (lf 7718199347) (lf 8560090965708674318344) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 878294295977984016) (lf 972886377069412422) (lf 7748434236364146507923)) (node (lf 16443138213) (lf 8855301925681393827856) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956933029675210) (lf 1117024657037197396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284712) (lf 8117306064141126238228) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361557) (lf 963862690173468712) (lf 10537361557) (lf 10537361557)) (node (lf 1135012671697289372) (lf 85768350105628) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7315693605) (lf 1044916484390510612) (lf 7315693605) (lf 7315693605)) (node (lf 2023647) (lf 129753378816036) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 8707854088174666743850) (lf 4764803079)) (node (lf 56628540137479) (lf 1080971125435793466) (lf 56628540137479) (lf 56628540137479)) (node (lf 129757137682572) (lf 9150404810258172526636) (lf 129757137682572) (lf 129757137682572)) (node (lf 139104396091565) (lf 1062958370959122502) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301723147) (lf 3244397) (lf 8117459203021131530290) (lf 5301723147)) (node (lf 1351104630041640972) (lf 138549404860512) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 64327135043605) (lf 1116992771199762486) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 6051198665889813790732) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 990910671452045392) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 8855419019271705673744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861204) (lf 105015306608690) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846315739) (lf 134150351650836) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 864785697394393132) (lf 270359) (lf 270359)) (node (lf 565315) (lf 6715389554328785485864) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 12819185706) (lf 16577798375) (lf 16577798375)) (node (lf 17249050873) (lf 1044925280483311652) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9740061023700435124228) (lf 3408193) (lf 14093533240) (lf 9740061023700435124228)) (node (lf 1384489) (lf 1116998271643877440) (lf 1384489) (lf 1384489)) (node (lf 999912930287337614) (lf 981879283209945132) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 1044956066809110620) (lf 16175194347) (lf 16175194347))) (node (node (lf 44532435656717) (lf 3408249) (lf 945864778902454340) (lf 44532435656717)) (node (lf 11142328850567594852366) (lf 6420223621556246741008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 8855365002464456196160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 765688906225369100) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942537) (lf 783715955829489692) (lf 14563942537) (lf 14563942537)) (node (lf 32439015923739) (lf 9297915703657241051164) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537232) (lf 1004411577682149384) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16980599021) (lf 9002920916466635718676) (lf 16980599021) (lf 16980599021))) (node (node (lf 1269903) (lf 837765199141748782) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 7084369471799921393704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 778320) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 8707854084876131860516) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 134151559610406) (lf 1204359)) (node (lf 12953329809) (lf 1135014320159031342) (lf 12953329809) (lf 12953329809)) (node (lf 5973352457) (lf 8855364989270316662824) (lf 5973352457) (lf 5973352457)) (node (lf 15906726059) (lf 108864469516344) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3490127) (lf 129755660517446) (lf 11476885643)) (node (lf 127554691580040) (lf 10939531348) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222074355730) (lf 9150449847353957941294) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303419347177) (lf 108860778528776) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422740499) (lf 92369916026920) (lf 1098993765584617540) (lf 3422740499)) (node (lf 16308953267) (lf 783705505637187600) (lf 16308953267) (lf 16308953267)) (node (lf 51133398212635) (lf 1117005965339394126) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950943288) (lf 1062926485121695756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111115) (lf 1134996726765027356) (lf 14698111115) (lf 14698111115)) (node (lf 16980074669) (lf 7084369465202851627036) (lf 16980074669) (lf 16980074669)) (node (lf 1925315) (lf 14966489108) (lf 1925315) (lf 1925315)) (node (lf 974943) (lf 8117333094534983532580) (lf 974943) (lf 974943)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 129753781469226) (lf 2483200005)) (node (lf 11611218085) (lf 1135007172595253302) (lf 11611218085) (lf 11611218085)) (node (lf 13893197963) (lf 9298275998224501112872) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314407980) (lf 127550328922180) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537279629) (lf 3318163) (lf 129756868477016) (lf 10537279629)) (node (lf 129205167055019) (lf 1135024766928781398) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 9298239972726016966702) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1044909887320522760) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039678521843730) (lf 878297594512916496) (lf 1098987168514834502) (lf 1243039678521843730)) (node (lf 2007189) (lf 927820694518611984) (lf 2007189) (lf 2007189)) (node (lf 9224371956382669815962) (lf 1080981565830070358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410180968664) (lf 7748380189865518874644) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14832345243) (lf 1080956277062172707) (lf 14832345243) (lf 14832345243)) (node (lf 516143) (lf 963856088607408156) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 90166329376804) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 8117369123332002562084) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11945934898) (lf 11208302727)) (node (lf 96218610196615) (lf 927847087293972544) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 8855301941074556616748) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484269) (lf 1044946171204460618) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 3408241) (lf 8117513246216660074546) (lf 9731956875)) (node (lf 130303739125925) (lf 1135039058432458864) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426915254343) (lf 1116992771199860790) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172250566740) (lf 90169349013516) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1761431) (lf 107212048171024) (lf 8117540285406610391122) (lf 1761431)) (node (lf 1107989974220161190) (lf 1134986279256850448) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103053766813) (lf 118760074371160) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 1098959680723943444) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 981879287706239020) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 774711500521963560) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 93464864358442) (lf 16040911015) (lf 16040911015)) (node (lf 17249018049) (lf 7969885242734605287460) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9731907717) (lf 3522881) (lf 15838576696) (lf 9731907717)) (node (lf 31338833174537) (lf 113260637093966) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223439) (lf 1135001672419639340) (lf 6510223439) (lf 6510223439)) (node (lf 16040943823) (lf 6051162634893771505672) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728588) (lf 3187075) (lf 1062958370958917700) (lf 10035389081661512728588)) (node (lf 131403384971407) (lf 7600815242275805528080) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 1080969471202066496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 8117333081340843999244) (lf 16712130803) (lf 16712130803))) (node (node (lf 118757323341960) (lf 837759151358033948) (lf 118757323341960) (lf 118757323341960)) (node (lf 11585104751532957843482) (lf 7084324429206577840156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106390194929471083827036192) (lf 972852292678778888) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050869) (lf 8560235087493820203028) (lf 17249050869) (lf 17249050869))) (node (node (lf 1564823) (lf 927837191689322542) (lf 1564823) (lf 1564823)) (node (lf 5973270597) (lf 8855256902879259574312) (lf 5973270597) (lf 5973270597)) (node (lf 132506789388457) (lf 14497079384) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375377) (lf 9003074047650059616292) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 8707628905994274553894) (lf 286725)) (node (lf 2214830097) (lf 981880387217866798) (lf 2214830097) (lf 2214830097)) (node (lf 5436399625) (lf 8855274917277769089064) (lf 5436399625) (lf 5436399625)) (node (lf 1080992019110461608) (lf 15839256684) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1006739467) (lf 3293509) (lf 14093533252) (lf 1006739467)) (node (lf 57727112224777) (lf 113260637192270) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434513) (lf 7084387489496965791790) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 90169080578056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 720655664502898824) (lf 3441021) (lf 1098989367538040900) (lf 720655664502898824)) (node (lf 1071961176664227982) (lf 9297915697060171284496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769431) (lf 8855419045659984740416) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 9395798028) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 927848736091652124) (lf 6107144219) (lf 6107144219)) (node (lf 16845856939) (lf 774704904257503260) (lf 16845856939) (lf 16845856939)) (node (lf 106994141370981130044981282) (lf 666609717040283660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980549869) (lf 8707854076080038838292) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1098969576328691750) (lf 1597579)) (node (lf 417827) (lf 927841589735833654) (lf 417827) (lf 417827)) (node (lf 12101532535098593280008) (lf 1080956277062533160) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 15772246187) (lf 127550328922168) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3293523) (lf 14764703824) (lf 15944059559941)) (node (lf 58827831877675) (lf 131948912214083) (lf 58827831877675) (lf 58827831877675)) (node (lf 1089990970954113218) (lf 981880382318870574) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663541480) (lf 120955406614536) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013707411) (lf 117660831105059) (lf 1098999263142838340) (lf 12013707411)) (node (lf 133602945163411) (lf 7084369458605781860368) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 1117010363385823316) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 8707854071681992327180) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10477894764999764770828) (lf 819747502097350696) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953428125) (lf 864776896805077020) (lf 12953428125) (lf 12953428125)) (node (lf 1876069) (lf 1004411578487455764) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 108862657576996) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 1062942977796014122) (lf 11074084997)) (node (lf 15369347237) (lf 927848738104918074) (lf 15369347237) (lf 15369347237)) (node (lf 15906611403) (lf 9150368781461153497132) (lf 15906611403) (lf 15906611403)) (node (lf 132507057873069) (lf 122608834707526) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 129757942218856) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 1117012567442522202) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133264076821) (lf 7896071254737473241142) (lf 51133264076821) (lf 51133264076821)) (node (lf 16309182643) (lf 8117459179931387346952) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220755) (lf 864780748316999696) (lf 9003056051943247773766) (lf 1220755)) (node (lf 31339772796951) (lf 981863889644453904) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605909) (lf 1117012562409160794) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255332411) (lf 108861583835156) (lf 8255332411) (lf 8255332411))) (node (node (lf 14832378013) (lf 1134999476013858856) (lf 14832378013) (lf 14832378013)) (node (lf 1581121) (lf 1080949679992864796) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 945846088077295652) (lf 16443547813) (lf 16443547813)) (node (lf 8658067521) (lf 1062939679261130788) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 127555295051826) (lf 13355901063)) (node (lf 127005875364007) (lf 963877535526600768) (lf 127005875364007) (lf 127005875364007)) (node (lf 100948774286038799349235726) (lf 963864884029325356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 1044950569250971730) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3539313) (lf 120952453627960) (lf 13892706443)) (node (lf 15906218149) (lf 6346382602065745772560) (lf 15906218149) (lf 15906218149)) (node (lf 119311441748167) (lf 102261024522298) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980582645) (lf 8117306059743079727116) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429905047) (lf 1134996725959720976) (lf 9003002018643323879512) (lf 14429905047)) (node (lf 66524816023607) (lf 6715371533333206204444) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 12818907144) (lf 778331) (lf 778331)) (node (lf 14020102025499227619436) (lf 990873288056537108) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 86441664369572614215221262) (lf 1080958479508570156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5302181895) (lf 9297933724652820332584) (lf 5302181895) (lf 5302181895)) (node (lf 1908841) (lf 1564740) (lf 1908841) (lf 1908841)) (node (lf 3260675) (lf 972867685371740196) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 111061815083046) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 1080959575597105187) (lf 6509830161) (lf 6509830161)) (node (lf 5973352517) (lf 7896071247040891846696) (lf 5973352517) (lf 5973352517)) (node (lf 1925227) (lf 105015306289202) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3162443) (lf 15838576708) (lf 5033517067)) (node (lf 128104447402149) (lf 1117005970372755534) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192721) (lf 9150422825756193669166) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184976) (lf 8560027915313891016712) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 87970662170760) (lf 3383707) (lf 127550328799300) (lf 87970662170760)) (node (lf 63225878470707) (lf 7600833256674315042832) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120901717) (lf 1135012667535917120) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 118756651761676) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 981874339434151964) (lf 10537361555) (lf 10537361555)) (node (lf 12953542829) (lf 6862972507520915324956) (lf 12953542829) (lf 12953542829)) (node (lf 1876163) (lf 891789698409218060) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 91270471270436) (lf 1056891) (lf 1056891)))) (node (node (node (lf 872488965) (lf 3326245) (lf 11409063978) (lf 872488965)) (node (lf 1466531) (lf 981884785264377910) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 8855401018067335692328) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68726792478765) (lf 111057050353732) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887652997285959254020) (lf 3408215) (lf 118761349382226) (lf 9887652997285959254020)) (node (lf 90068884532266470469812234) (lf 138551552344148) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 1135002771931168814) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 7305712368694143107080) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 7748542346939895201862) (lf 12013756563)) (node (lf 1466517) (lf 864770298930003984) (lf 1466517) (lf 1466517)) (node (lf 121510733373595) (lf 131948912312404) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283609) (lf 738671707312914452) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478164980977407000588) (lf 878307491728326696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2072749) (lf 927827291588378652) (lf 2072749) (lf 2072749)) (node (lf 7047258149) (lf 972882532805312532) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 118758262374436) (lf 2056431) (lf 2056431)))) (node (node (node (lf 738671712145571973) (lf 3522863) (lf 1062942977796210730) (lf 738671712145571973)) (node (lf 30239321546759) (lf 102265520914490) (lf 30239321546759) (lf 30239321546759)) (node (lf 15839494346) (lf 819749695819005996) (lf 15839494346) (lf 15839494346)) (node (lf 16175177957) (lf 1004421477447696454) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154255887) (lf 3309923) (lf 990889780730855474) (lf 3154255887)) (node (lf 59926403964965) (lf 131954482479200) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045637) (lf 9150512902146787754038) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306159701) (lf 972852292208951304) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237015) (lf 89619862028304) (lf 9003002010946742485066) (lf 1237015)) (node (lf 65424633258007) (lf 1134986279256752144) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555767837) (lf 1117024657037197408) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 120956211920916) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345229) (lf 819749701120606252) (lf 14832345229) (lf 14832345229)) (node (lf 1441222253865320480) (lf 9298239962830412316700) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7986798631) (lf 12819152934) (lf 7986798631) (lf 7986798631)) (node (lf 8657969249) (lf 945846087204765732) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 22541129293829) (lf 3522875) (lf 13288128568) (lf 22541129293829)) (node (lf 8486285992611741450374) (lf 107215269396544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 963864884700430380) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 1044953867785855064) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 1098993765584617528) (lf 7600842263877932630150)) (node (lf 1433647) (lf 702640713149677584) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 981886979791339578) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 91268860657676) (lf 2023543) (lf 2023543))) (node (node (lf 10805747849) (lf 774708756574732316) (lf 10805747849) (lf 10805747849)) (node (lf 1405189058262908968) (lf 756690505747988508) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827031) (lf 74773166587912) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 7748524305053594992660) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564833) (lf 1135001675037114412) (lf 1564833) (lf 1564833)) (node (lf 127007486173319) (lf 7895990182247599030312) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642281) (lf 13557555274) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326211) (lf 9002956954059747770404) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 120957419880486) (lf 1335429)) (node (lf 12953329821) (lf 1116988376039227438) (lf 12953329821) (lf 12953329821)) (node (lf 5973254153) (lf 9298023796645367906344) (lf 5973254153) (lf 5973254153)) (node (lf 16040960235) (lf 1044932977064927282) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3359055) (lf 118760544075846) (lf 13624254603)) (node (lf 127554691580068) (lf 119857706909780) (lf 127554691580068) (lf 127554691580068)) (node (lf 102158438020456222141603906) (lf 7896071250339426730030) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209296) (lf 97865662087176) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1812111379) (lf 3506559) (lf 990907372917112900) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 9150359758868735950864) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 963883576398102606) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 134149814779916) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627475) (lf 1080953531236483100) (lf 12550627475) (lf 12550627475)) (node (lf 1532061) (lf 8855220867485170778140) (lf 1532061) (lf 1532061)) (node (lf 1892547) (lf 738671709124853780) (lf 1892547) (lf 1892547)) (node (lf 1007727) (lf 765702101170208804) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 118758665027626) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1080963977066709046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1134999473396383784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 118753631862852) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11610988683) (lf 3391835) (lf 134154512400466) (lf 11610988683)) (node (lf 129204361732267) (lf 1080981569252753494) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995625029) (lf 1116988373153349678) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 891787497708224520) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 774708755769425936) (lf 990900775847329862) (lf 1220629)) (node (lf 16443138197) (lf 9150449830861283524624) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 1135039055815114836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284696) (lf 9002749779680795328532) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121506572230805) (lf 981877088682983464) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 1080949679992766492) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 1062954525352886292) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 134151425392676) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 9003001993354556440618) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 1116999922454822970) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129757137682572) (lf 8855274919476792344620) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175177901) (lf 1099000917913403462) (lf 16175177901) (lf 16175177901))) (node (node (lf 3154239495) (lf 3342701) (lf 8560181060790966075442) (lf 3154239495)) (node (lf 1351139264859291660) (lf 138551552344160) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 102762974726248130400518164) (lf 1135007169977679926) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13724936103172250681428) (lf 81373255860236) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1237139) (lf 981874338628845584) (lf 1098997064119550032) (lf 1237139)) (node (lf 93696104730988573316399126) (lf 9298140877041540218896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12839492372788973043740) (lf 12818571320) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846315707) (lf 81368424316948) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 878307491996762156) (lf 270351) (lf 270351)) (node (lf 614467) (lf 6862963506918730334248) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 801734198536060970) (lf 15638257863) (lf 15638257863)) (node (lf 17249050865) (lf 1062939679261229092) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9731907719) (lf 3440961) (lf 14496235576) (lf 9731907719)) (node (lf 31338833174565) (lf 1116999922857476160) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998050958) (lf 9298140892434703007788) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 1062970471157170268) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3424633) (lf 972886377069330500) (lf 10035172900632860393480)) (node (lf 11142328850567594819598) (lf 6715371526736136437776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 9150512907644345892928) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896951) (lf 765688907030675468) (lf 7986896951) (lf 7986896951))) (node (node (lf 87970997764232) (lf 878297595318222876) (lf 87970997764232) (lf 87970997764232)) (node (lf 67623924949035) (lf 6420241642551826022428) (lf 67623924949035) (lf 67623924949035)) (node (lf 106389051217826615441096736) (lf 122604673957896) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 16980599005) (lf 945837291111841812) (lf 16980599005) (lf 16980599005))) (node (node (lf 1564827) (lf 878304193596047406) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 7600878305864728363048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 1826896) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244301) (lf 9003001990056021557284) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 801731996895559718) (lf 1335431)) (node (lf 1335331) (lf 837769597188259894) (lf 1335331) (lf 1335331)) (node (lf 7047094281) (lf 9150512894450206359592) (lf 7047094281) (lf 7047094281)) (node (lf 16040943819) (lf 108858027065400) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3539279) (lf 134153707094086) (lf 13624369291)) (node (lf 127554691563656) (lf 6443139139) (lf 127554691563656) (lf 127554691563656)) (node (lf 133605361377491) (lf 9298023799943902789678) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 111059801817096) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570256915) (lf 94568939282476) (lf 990910671452045380) (lf 5570256915)) (node (lf 12550824083) (lf 7895990169053459496976) (lf 12550824083) (lf 12550824083)) (node (lf 67626072694859) (lf 1135020364117311566) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 1098955282677530636) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373275) (lf 1135014318951071772) (lf 14698373275) (lf 14698373275)) (node (lf 16980074653) (lf 819740899725983772) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 860285395295158292) (lf 1925283) (lf 1925283)) (node (lf 909407) (lf 8560054952304818077732) (lf 909407) (lf 909407)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 134151828045866) (lf 4630683653)) (node (lf 95119098552453) (lf 1135014320695902262) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772377291) (lf 6862972516317008347180) (lf 15772377291) (lf 15772377291)) (node (lf 13429788191944845590572) (lf 129749620613188) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11611021453) (lf 3375457) (lf 134154915053656) (lf 11611021453)) (node (lf 129205167022219) (lf 119857706958938) (lf 129205167022219) (lf 129205167022219)) (node (lf 46734814781461) (lf 9298276001523035996206) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1098953083654275080) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243039678052057092) (lf 819744752043212816) (lf 7969939304621831503942) (lf 1243039678052057092)) (node (lf 16443023509) (lf 8855364976076177129488) (lf 16443023509) (lf 16443023509)) (node (lf 1810525) (lf 1117010363385905238) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 9002758786880050085908) (lf 2056315) (lf 2056315))) (node (node (lf 88521223348365) (lf 1080956280485314600) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 981870487116922908) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 122606552907812) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 8560090981101837107236) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3178809) (lf 11946033202) (lf 13355786375)) (node (lf 127005338443943) (lf 927848738507571264) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028331806795) (lf 9150449846254446313516) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298240007368016167084) (lf 122610042732624) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956871) (lf 3441009) (lf 8560235103986494619698) (lf 9731956871)) (node (lf 11611234445) (lf 1135039060579942512) (lf 11611234445) (lf 11611234445)) (node (lf 103367511432038939215151174) (lf 9150666024534118629430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028083) (lf 738667308461096972) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 1080953530431176720) (lf 9002984000946279481426) (lf 12282159251)) (node (lf 1107989974220161174) (lf 9150666003643397701648) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353181) (lf 120959097626716) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 891794094777991188) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778267) (lf 981891932693938220) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 7895981175048344272936) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1044928579018416170) (lf 16577781959) (lf 16577781959)) (node (lf 17248952513) (lf 8117459195324550135844) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 16375513144) (lf 92918464454789)) (node (lf 57728185999399) (lf 113262784577614) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965263) (lf 9150666019036560490540) (lf 7583965263) (lf 7583965263)) (node (lf 16040943791) (lf 76974940848136) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728584) (lf 3219847) (lf 1098987168514752580) (lf 10035389081661512728584)) (node (lf 131403384938639) (lf 756683907872915472) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 1116998268757901376) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8560054939110678544396) (lf 16712130791) (lf 16712130791))) (node (node (lf 118757994446984) (lf 878304192388087836) (lf 118757994446984) (lf 118757994446984)) (node (lf 12550824107) (lf 7600833263271384809500) (lf 12550824107) (lf 12550824107)) (node (lf 876645) (lf 1004421473286946824) (lf 876645) (lf 876645)) (node (lf 141304224653533) (lf 9002956945263654748180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826967) (lf 927848737299611694) (lf 1826967) (lf 1826967)) (node (lf 7047012421) (lf 9297978760649094119464) (lf 7047012421) (lf 7047012421)) (node (lf 136904835899561) (lf 14496292952) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408145) (lf 93469628776486) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 97867675353126) (lf 90119)) (node (lf 4362346525) (lf 981891932828155950) (lf 4362346525) (lf 4362346525)) (node (lf 7047159879) (lf 9150422822457658785832) (lf 7047159879) (lf 7047159879)) (node (lf 1117020816129425576) (lf 15838576735) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2885787659) (lf 3342661) (lf 14496235588) (lf 2885787659)) (node (lf 57728185999369) (lf 113262784675918) (lf 57728185999369) (lf 57728185999369)) (node (lf 7584096337) (lf 837765193840148526) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 738665110243147784) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 3506557) (lf 115454224498756) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 6420241635954756255760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120901719) (lf 9298140903429819285568) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 108861046964236) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644179) (lf 89620667334684) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 8855211860285916020764) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 765688908842614796) (lf 1892581) (lf 1892581)) (node (lf 16980549853) (lf 9003001981259928535060) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1335443) (lf 3227941) (lf 9002956955159259398182) (lf 1335443)) (node (lf 1351843) (lf 927848737836482614) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 1116985074618368040) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 129755190755384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 3342675) (lf 15570108496) (lf 24740957921293)) (node (lf 32438747488267) (lf 131954482479188) (lf 32438747488267) (lf 32438747488267)) (node (lf 981902380672499858) (lf 95663954755630) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140753663525096) (lf 127552476479496) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161191059) (lf 119859854393379) (lf 1062977062656868420) (lf 14161191059)) (node (lf 133603213598867) (lf 819734302656217104) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 119853210615892) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554777) (lf 9003001976861882023948) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127537679366701088780) (lf 878301994170105896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980123821) (lf 8855301932278463594524) (lf 16980123821) (lf 16980123821)) (node (lf 7315726437) (lf 122605479264276) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 111061680865316) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 1062942977796112426) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 102265520816186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832722061) (lf 9297942734051098345516) (lf 14832722061) (lf 14832722061)) (node (lf 16980484331) (lf 945864779774967878) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 3514795) (lf 134155988795496) (lf 1171471)) (node (lf 8633913991695749628042) (lf 1135026963804553306) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610181) (lf 864791190456238134) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 8560181037701221892104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 878307490117713936) (lf 945866977925791818) (lf 10537312389)) (node (lf 31339772698647) (lf 79171280338960) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294557) (lf 1135026961187078234) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255266875) (lf 9932767252) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537312397) (lf 1135014319756378152) (lf 10537312397) (lf 10537312397)) (node (lf 1441187619047669792) (lf 1116978477548699676) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1099008067021611172) (lf 972867685841567780) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 8658034801) (lf 1098968476816965668) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 129754318340146) (lf 13356032135)) (node (lf 127005875298439) (lf 981890282822516800) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929465358) (lf 94564443127852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 1062964968028889170) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3178869) (lf 134148203774008) (lf 11745222791)) (node (lf 130303739076749) (lf 6420169578360718196752) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415315) (lf 1080966172667183162) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712114405) (lf 8560027917512914272268) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659209) (lf 1135014318145765392) (lf 9003056064037875679324) (lf 10134659209)) (node (lf 66524279136297) (lf 6862945485923151052828) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 105012487716872) (lf 778327) (lf 778327)) (node (lf 14020102025499227619420) (lf 1044916484390289428) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319067) (lf 1080958476085649452) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 7084333443002902364200) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 778308) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 1044925280483409956) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 11140726822) (lf 1106053)) (node (lf 6510092321) (lf 1080959579020197934) (lf 6510092321) (lf 6510092321)) (node (lf 7047094341) (lf 864783493874843688) (lf 7047094341) (lf 7047094341)) (node (lf 7315742795) (lf 97862910771250) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3244363) (lf 16375513156) (lf 9597722763)) (node (lf 128104447402121) (lf 1135020366734786638) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 9297996778346138517550) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 9002749773083725561864) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 87970662154376) (lf 3408255) (lf 129749620490308) (lf 87970662154376)) (node (lf 11289668611578869858322) (lf 774698306382430224) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120967257) (lf 9150666030031676768320) (lf 8120967257) (lf 8120967257)) (node (lf 66528440295481) (lf 120955675049996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 10537361547) (lf 10537361547)) (node (lf 12953542813) (lf 7084333436405832597532) (lf 12953542813) (lf 12953542813)) (node (lf 1876131) (lf 945832893937762316) (lf 1876131) (lf 1876131)) (node (lf 1056887) (lf 93469494558756) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 108863060230186) (lf 1409359877)) (node (lf 1351717) (lf 981891933365026870) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 981877084186689576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 14965932100) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95117487743115) (lf 3424599) (lf 120960372670546) (lf 95117487743115)) (node (lf 90068884532267569981440010) (lf 981902379597906006) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51133264076883) (lf 963865984212058158) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679219) (lf 7748434226463977652232) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 878287698908119056) (lf 9002920943954426413126) (lf 14161240211)) (node (lf 2007219) (lf 7896071233846752313360) (lf 2007219) (lf 2007219)) (node (lf 138003407855819) (lf 136347495694420) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238745) (lf 7748371182666264117268) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164982626875768844) (lf 927833893154439208) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 2072733) (lf 8855364982673246896156) (lf 2072733) (lf 2072733)) (node (lf 7852630117) (lf 972858889748545556) (lf 7852630117) (lf 7852630117)) (node (lf 2056383) (lf 120957285662756) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1543577607) (lf 3162419) (lf 8117513241818613563434) (lf 1543577607)) (node (lf 56628540153895) (lf 107214866743354) (lf 56628540153895) (lf 56628540153895)) (node (lf 14765605004) (lf 819749696624312364) (lf 14765605004) (lf 14765605004)) (node (lf 132507057823917) (lf 990900776048754758) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301739535) (lf 3342691) (lf 1044932977064607794) (lf 5301739535)) (node (lf 59926403964941) (lf 136350381572192) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995510293) (lf 100062001266742) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867109) (lf 1044909887320621064) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838659603) (lf 107212048072720) (lf 990907372917112912) (lf 5838659603)) (node (lf 65424633159703) (lf 963849491537641488) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057693) (lf 1135039055815114848) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 127553281785876) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 837764099630121004) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140750441922720) (lf 9298275991627431346204) (lf 140750441922720) (lf 140750441922720)) (node (lf 6912794663) (lf 990883183862710310) (lf 6912794663) (lf 6912794663)) (node (lf 8657969217) (lf 972867685371641892) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1140924421) (lf 3350935) (lf 13556596792) (lf 1140924421)) (node (lf 8486322021408760414342) (lf 1080969474624847936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 8855401020266358947884) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927727) (lf 1062968266563772504) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 3252619) (lf 1062970465587003448) (lf 1187857)) (node (lf 25841409253391) (lf 8855139796094808195088) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164807) (lf 1080966172667281466) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 93467883945996) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942549) (lf 774704902311346204) (lf 14563942549) (lf 14563942549)) (node (lf 1405189058732695592) (lf 8855193845887406506012) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1827023) (lf 122604673859592) (lf 1827023) (lf 1827023)) (node (lf 16980599029) (lf 9002902902068126203924) (lf 16980599029) (lf 16980599029))) (node (node (lf 1826977) (lf 819750800632234030) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 783718700582027304) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161833) (lf 655423) (lf 7584161833) (lf 7584161833)) (node (lf 3350935) (lf 8560262117887677497380) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 127554489745446) (lf 1597573)) (node (lf 1319057) (lf 1116999921649516590) (lf 1319057) (lf 1319057)) (node (lf 7046995977) (lf 927833887852838952) (lf 7046995977) (lf 7046995977)) (node (lf 16846266603) (lf 6375899192) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3440975) (lf 120959567364166) (lf 11476787339)) (node (lf 1044928033423917192) (lf 119859854393428) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438002440724053245970) (lf 864786792409727022) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132188991568) (lf 9127264264) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3422724115) (lf 3539327) (lf 1044950569250865220) (lf 3422724115)) (node (lf 12550856883) (lf 6862972500923845558288) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 981897974907617358) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 1062926485121597452) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 1080971123422527516) (lf 14698111123) (lf 14698111123)) (node (lf 2072763) (lf 9150368772665060474908) (lf 2072763) (lf 2072763)) (node (lf 1892515) (lf 12819005460) (lf 1892515) (lf 1892515)) (node (lf 1007711) (lf 7305676355290286866468) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 120957688315946) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 1080971125167358006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698537163) (lf 9150666016837537234984) (lf 14698537163) (lf 14698537163)) (node (lf 110016824881924623630630956) (lf 120952453627967) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95117487743109) (lf 3490139) (lf 120960775323736) (lf 95117487743109)) (node (lf 129204227498123) (lf 1080981571400237142) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327672045651) (lf 1135002771931267118) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 74772159954952) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190509573) (lf 878296495001272336) (lf 1044943972181082182) (lf 46731190509573)) (node (lf 1351829) (lf 927820693713305616) (lf 1351829) (lf 1351829)) (node (lf 9224371956933029675162) (lf 1135043453861691476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933528) (lf 91269397528596) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10537361549) (lf 92369916264488) (lf 10537361549) (lf 10537361549)) (node (lf 516155) (lf 1116978477548601372) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 1098983322371915796) (lf 7852564517) (lf 7852564517)) (node (lf 1958111) (lf 7305712384087305895972) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 8707908131370195288106) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 1135009371618508858) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15839494284) (lf 864785692092792876) (lf 15839494284) (lf 15839494284)) (node (lf 16980484325) (lf 945866978798223434) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723143) (lf 3285391) (lf 945853783786258482) (lf 5301723143)) (node (lf 11611234469) (lf 1117024659922944112) (lf 11611234469) (lf 11611234469)) (node (lf 1761367) (lf 963870382258569270) (lf 1761367) (lf 1761367)) (node (lf 13724918087124272316500) (lf 666609715228344332) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1237127) (lf 981891930814890000) (lf 1044956066809086032) (lf 1237127)) (node (lf 135801968418983) (lf 1080943082923098128) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 12818571332) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 945837291111645204) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 927836092177694764) (lf 778273) (lf 778273)) (node (lf 680003) (lf 7084324435803647606824) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 93464864161834) (lf 15638257831) (lf 15638257831)) (node (lf 17249050817) (lf 1098968476817063972) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 92918464454791) (lf 3473729) (lf 14764703800) (lf 92918464454791)) (node (lf 22542605918217) (lf 1135012670153392192) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 1080958476085887020) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 1098999268176199772) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 990900775847247940) (lf 82209907356971112272592904)) (node (lf 96218744414351) (lf 6862945479326081286160) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571222) (lf 981890277923520576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 7305676342096147333132) (lf 7986798647) (lf 7986798647))) (node (node (lf 972865490509791368) (lf 819744752848519196) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11584834533905444192282) (lf 6715389547731715719196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106390194929471084095537184) (lf 945830694914506760) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719085) (lf 7969939277134040809492) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826971) (lf 864786796906020910) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 819747496795750440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 14094426194) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293453) (lf 8707908128071660404772) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 8560090982201348735014) (lf 1597575)) (node (lf 303139) (lf 878304194132918326) (lf 303139) (lf 303139)) (node (lf 7047159817) (lf 963862685006069800) (lf 7047159817) (lf 7047159817)) (node (lf 16040943787) (lf 122608834625592) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3162451) (lf 118760812511306) (lf 13624500363)) (node (lf 1400875) (lf 13087014996) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 927837186387722286) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 9127460872) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570453523) (lf 107215269134371) (lf 1098997064119550020) (lf 5570453523)) (node (lf 16308986035) (lf 783705506442493968) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961290) (lf 9298239990318203011150) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643491687329514818043960) (lf 8707754992490189996044) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8043618171440365453450) (lf 774711497837576227) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581229) (lf 9150404801462079504412) (lf 1581229) (lf 1581229)) (node (lf 1990851) (lf 105013293023252) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 97867541135396) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 801734195918815274) (lf 4630814725)) (node (lf 11342749829) (lf 864793393975787578) (lf 11342749829) (lf 11342749829)) (node (lf 14698504331) (lf 7084333445201925619756) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314358828) (lf 134153237332036) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537246853) (lf 3408225) (lf 127558113624156) (lf 10537246853)) (node (lf 6862972516324592599178) (lf 119859854442586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158293) (lf 837769591886659638) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 891787498379329544) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 878301992559493136) (lf 9002956972751445442630) (lf 10182981046450943836164)) (node (lf 134152365310100) (lf 9150512881256066826256) (lf 134152365310100) (lf 134152365310100)) (node (lf 53332555817045) (lf 1135024762163822678) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615707) (lf 93468420816916) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 1080956277062393896) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 8855419025868775440412) (lf 1564859) (lf 1564859)) (node (lf 15638241445) (lf 891802892548751396) (lf 15638241445) (lf 15638241445)) (node (lf 8658067577) (lf 972867685371543588) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 115460666966066) (lf 11208351879)) (node (lf 100616656707719) (lf 105564055699520) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 927836086876094508) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 972892974609006674) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3457393) (lf 8117540267814424346674) (lf 11745239183)) (node (lf 15906218155) (lf 1135043456478969976) (lf 15906218155) (lf 15906218155)) (node (lf 103366625961301253300994070) (lf 9298276005921082507318) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114419) (lf 738667309266403340) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642899) (lf 1080971122617221136) (lf 8707854110164899299410) (lf 14429642899)) (node (lf 1107989974220062870) (lf 9298239956233342550032) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138553297944732) (lf 1004384089891045384) (lf 138553297944732) (lf 138553297944732)) (node (lf 2072701) (lf 909808493555908628) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 94568939520044) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 774711501327269928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 12819251250) (lf 16577781927) (lf 16577781927)) (node (lf 1157563659344281792) (lf 8560181053094384680996) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11342520453) (lf 3178821) (lf 13288128580) (lf 11342520453)) (node (lf 57727112241161) (lf 963883583041880142) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 9298239971626505338924) (lf 5436465169) (lf 5436465169)) (node (lf 16040911055) (lf 630578719186059272) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512712200) (lf 3375485) (lf 111056043720772) (lf 10035389081661512712200)) (node (lf 855780147877691534) (lf 756683908678221840) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348821) (lf 1135012667535818816) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 8707628891700623392780) (lf 16712130775) (lf 16712130775))) (node (node (lf 118757994430600) (lf 864780749122306076) (lf 118757994430600) (lf 118757994430600)) (node (lf 12550824091) (lf 774704903452196892) (lf 12550824091) (lf 12550824091)) (node (lf 942181) (lf 1044909887320743944) (lf 942181) (lf 942181)) (node (lf 17249050861) (lf 8117540251321749930004) (lf 17249050861) (lf 17249050861))) (node (node (lf 1564815) (lf 95668451049518) (lf 1564815) (lf 1564815)) (node (lf 4765294601) (lf 7084387486198430908456) (lf 4765294601) (lf 4765294601)) (node (lf 136905372803241) (lf 14765514844) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457297) (lf 6567806593440074252326) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p35983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c2162c22b058912b61ee84ac894f0f742534269845209a21fac3d907e913ee2b684fa89f315b427c44f78ada13da1acc3c106b10d761e0835c865308b419442c784560b1a1fbc3d907ed0fce1ec83f287df0f641f743f187b20fc2255c3dd095513ce2b684f289eb15b427a52a78cee45f229dc56b0a7514de2b585368a6b15ac29a45398ad614e2929c5c324a548de1159236a37715b48dd51c78782471a952c6790d494a8e086805f04d90c0e134826f0bb60c0a950cfb50ec23eba40cc81903c94a7e8c28178901322ec404813c906f23dc41b485b91ee216a94ec05f04014a5e94b86d6a53719e434f5299842e043294bc88511d53cf679d8f3ca52b4884475529380be4a3413652918bbe175c399528f8c82192c2d142fd8f760bf4100528d81ce038c014528b802e163412352898b2a007c136528787821c040ac835ca043158c3e885769eef3ddc25984cb098e3d827bbcf77097e12ec7b14f779eee134c88944a987ba12a279dd2871e76134c8105287897e12ec79c52858a9a495a941c3c301be46b2940c227008a49242c38246a4ff081c93ec183035149ee25f9114a22f134c25f9116a4f3066c06d8200a43b1f242b39271092222cc45a890d120622f4456921d03a6138293bc5bb0c0d49d61049273919206a440ac87d1029495e1079256a4e3062c3a484910a413f4610b81749e673ccc7e68f2d09723f422bdc5630af549be2b68512a4db175c303526b8cea19cc2d15269878205641ac52678ac61f2490e871924cb230447ac8f711e9498e2b182090a9a15da930c20724ae308a92fc5d70c0549767c39125097a4582813c7a30f561e2a254c6c5095140962b6917f24921c1c27c4f3d9e7a409c25e9024a4b7423c7a984bd216912a609884a8a4b31f548f292470b45495e2b187d10aee47b48bc525587b618942d1525380920b9c123525183ce07c40ba483d8c22021c2c282ab119e21bc41e524f83de07f40ba524d824e12aa925d2472493016c13752478bbe176c3dd4313844a0c4a922c21102e93fae1ee812709513cce7f58f2f096a3cca7f5c4cf097a3faa8f2c7d523c9490e1ee84a88fe322ec3f85241842e05f291fc15906bd48f61ec85d507e548ee87e910508b644428cec2290bae09aa422d19d108948e606682f48b9b1734358834b0b0a095c3f788cea46f189404f82c4860b0f0c1825235860248ce340867d0b4548c61118087055948be3d587a10e7148b63e08766a457056c27b519387aa184c8c98223011a0ab2914c5b107bd221645d8884a44f079c0f8817ca44b046401d84bf237a488e8da813ca44322ec40451e187a6068c8e091e1110e202e437880aa43f16442c9875ca2ff17848bf521d8a1615da90dc6670776033417952199202240c46d521781be042a90ac7c3079b0ed410783cca427199c3188692a4231f141e5520f8ac61f342468578a41b16cc3088223010e472415588391045482e35784cb022e04f4189912b821e2012427d1f90fa61eea087c8fb109d042608781eb0211041e070810682ff05fc2db85b3225505fe7ea85af1fad05ee0bd81e902fd482609884ac86a30ee41a852078b7e091a8b5c3b522d548160149187064a0d72901c049048d480643891ff921a21128fec8bf101f240c40751fb82b605f28fcc74d0e96168a8fbc21b01be04328facfa9201e09dc74f4247844e091a136c22904d945fe114917e879f0ef41e751f3830a148a8f8c6670d2911d62b780eb08e947be2b1820f22d615e48f6c879118b231c46251eb82b208640be51e98e92062c1bc51e7877e1d648f2c6730f75478e2b583bf0eb61eea8ecc58523b218f28f0c4d3022e04fa8efc5ad046d1cee33c86a28e6f1cec3d18736a3bb234c41351db805a03c405551d991a223ec46551d78ec2134436c51c9843e00dc8e451d58c220b3c31c51d3842205e28e8c0c5036206f410051cf870608028e6c63d11032204469c8ef11a5472e0e0810301891f9e3f388e90db147261688238a38f1c2c0b2835ca38b024404791c382da059c10051c18b6a00f426983dea37f1a6c34c87baa37b16dc11c51bb8e16059427b51b9841207942bb8817121a22f28dbc13f236b20a4403c8d7100d2236056888d11f61fca8d9c7250e561eea8d8c6770d4546be0f581e9060a1ec41af51ad8cf20c12353c74f0a6d18fe04980c48c771ca439887ba8afb18fc2be863a8d431a843d286a6a347183c31e4005800a000c8d141218246048410051ab909e23ec47344758d0611d28d4c3c30605469e2b7868308f146960328028a3471abc18951a182b205d241ac56f08e91fbe3f78834a33f1e7c34a890b233b243446c519b91f6223241cc8fb107146563089194a333056c10048a38fce228a429c7e710a5465e44788ef114120c641888fd10a14656468863ca32710c43f5883aa32318f48c7c88d11f62342448c8fd10610bfe1e182fe8fd71fac448482f91f620ba8c6c0ff2317230c3ffc8e10ffd46260af81630051461e0b0815d005146160ab81550051460e06680fca3031a8c2dd86a4a2ff019c137517d8ad610dc23a41e383c6076c3a0837b0ed245ee432890d11fd45e61da83cc80ef01dc03e8028a2ef029c07a51759dde0b4481d51739db63ecc1678f8ea2e30b4478a516f842205640be4235843e08d28b6c05f00c608028b5c20f0795) (ReplayFast.packedGroup 6 0x1a4a9b7c7cd2576483a9b6c42708cd4d960539364a67b1f3c99e536b85fe0c1433e82c4a6d307cc3535367a31615ea9b2c0cd054203ec90d9363a3fe1fea9b0c1f902e94d7e8c3835ea6bb0364234535b8a9e4bf29acc75b0a754d5e10c83cea5fb082424680a7241e4bf446181db0ffe03ea05bc64f0b4502be05b80af00514d56281935387c64d4637c815309c54d3e32a86a08cdf1d040c183b70a9e1f0c1048563117a22fc432880f11d20dec1bc81a903561da43b39205010e184435781170c72234441c810f0b0a0aac18986f70cde232a9a6c081042e04129a5c48d25e94d260ac835ca5e719949795347819e11a42058694a68b03349a1d179260603ea193c755064d4d0606e810c864f06541938388a67f199c99ed30925c21a4a99dc81512113be61688ef8a673062c3a4837aa66f09dc07a533583564b1407d5333853e0baa998c05b04d94cbe33b80e12362042c2248834a65b197c351532ba576125a994c5d704d94b2633b80e10d4a46049648476a64f064c29c532580e203f2991c1850a924c8639f8522a63f21bc483531d886e14e298dc5b305a2472498cd1dd0c794bf610492fca62f10dc23a52db8e82464c33382a111b247fc43292db05e54c5607093138176042a0f1c7410ed2078c47f91ff05e54c464718694a61f10dc986c19d0eb614e2985c7b109f11a5e05e810a8d231a5c3c88690a613081c983c7cf22f14c16070810aa607200443c530181be46a297fc7d122f14bf690792fba3fa06aa97cc65123614bde06f92cea5eb1f448bc91ed092d4bce0678466a5e3038495352ef8b7a181a976c8df0d294bae0c181aaa5d302f422b52e78cca4b961f18468a5c71e348bc52e190f6239296fc0550fc221fa96ed2d10af54b6e0ed837aa5b3016404152d7830a1cfc2488520a5ab199434a52d3892e4b4646288e2a59f19e48d452cd8d0646a2965c67105e94b262ea8606a58f03f49338694a58b1ffc40852c38b7e49b2960c8a311054afe39f8520a43348643b452bd83f205f295dc769257323a445f52b7a41e4ad68c580fca56709fc7d852b18176073a957c885103d4ab646588bca55708541e7405980ae016410052938fd2207a8c6c48d231a483a93cc1e5119d49c607d869324cf200c47252598cee11da925c6770d3948fe39f88e0a473033c07e52359f4616d47da52298f86153c2bb522589763d0a90ece7d1d520b3c74952138caa1cea908c8df0d25483633c8300a41721b446452058ece16bc3b451f38452496217ec3c305f9474602391d0907b088c41e51ef878248128dcc56323710c0e1148302a3cb1bc490e51e18a16499a8efc3c1247d173611085cca3af0f0c91a51cb8452492a8dec225241546be1149292a04b08a481251938f82484a8c1c5af23ad45de1da91ee922f08148bb49158ad649e2489c56524e124463a691e4921b02348c94903877648e2480c3b5242123f610f922491f70f4c91448f785a24832477c03d23c123862b291f2918f07b48d748bb807646f245bc21f23bd21f602091ca861f08941874231843e08c2179c3bb05e50ab611182ac855f088c15742ab84460aaa21ac3d5086915e61059182892f158c2bc435387720d4a12bc22104ad0956110825485eb0eec17a42f187760bc2218c3d508610d561dc8354846f087c11b4233843e08ca11cc21f04710c5611283148623089418843cb876a0f2a1e4c3b507910f1e1da83c687bf0f4c1ef43d787ae125a24ac3d70929126e1eb849a8a47159429144678ad2119a28fc5650a3d206e43e881a90f721f443d486d90fa21b2426c87d1099200e43e880283cb231c0f24813918e204a44dc8c7113521be46388b69003231c400400d90de0032416c86f10591fe643787f890af21bc42b47e991761fa23fbc8bb0fed229645d88a491bf238446f489991c22262445c8e11115212647088489087238442148a991ee22a2457c8f7115d222647b888891d3240c48048b5920622d2433c90310cd210648188409197243446547ed921a1fb2459c90d116522ae48688aa912b243444a4865921a219242cc90d10b1235e46b88e89173235c45c486191ae2182447c8ef111d1fd647787f490bf23f442f458591f616123f0c8fb0fc1227e47d889e8f3f244c3cf490f922e1e7a485c90f0f3d233e48a879e919b24443cf48cb92161e7a2c2c8cb0b0920864678584903f23342c241e5903e079240ec81d03c9206e41081e4902f206c0f247ed902e0792006c7ed00191fa63f4800c8fcb1f9400647e38fc600323f0c7e100190dde1db837686f30edc1bc437b876e0dea290c5650a4113762b384dc89c3159c27044df8ace137a271c56709c511962b4846488d315a4234442f87aa10ba219c3d5086510b61ea842c89330f5c24c45778ac615da2b9c5630ae515d62b18574a043083c810528185164a02353c56b0d4d49261149248a45715b4915525584564952926c3dd2499483e106920ea2d71f448b552a98436485a904c6c5241147061e991c0a39316cc8e451e9876e47a28d6c3c323590c061e18300860f0f0c18344798ade11e215fc22b057d0b0e11582c2858308ac16045338ad614ca221c3db088511ce2b7847288e315bc23844778ade11da1adc3c106b50d7e1e0835e86c30f041b044a587ba12921c4c3bf071109be114826e84d708a413542718452)) (q (ReplayFast.packedGroup 6 0x20ee41d87f7296153ae35c9242a9d3046409e54e3878237341e1919d051e35946e694d329c63792a73c72f0c01539619f94c18b7a1e1ca6054e387fe37aaa70c3bf07820f0ca67c2c1299e0afa422d493108a240a669c36319a5537e2e087830dd5537629284a49fd71ae47f554db8c4a027c16354d98c2610c2a6bc5b7046d53562b480d903c922de08b88b6a9a70f041e194d18bc2019c13854cf8b22006413854cd904620ac413919b0fee234c21880ab090a18e29d8d3b10351532e27294c980ba0fd2a63c08d0c2610caa62c789039a0ecaa61c88507bd530639794bf8d721baaa5ec03b027952ee1df83c1266704c436283288feb028c999423184621fd405554b983f607b40ba54b7877e0f0ca575383877e0f0c9c148098d5e045c4048365296552d63578117296a2026189880910a952d61b394b3827a4a5436b54b1810e02b23fac7f5104d52be04982be916f04f48da88b6a95b00ec09e91b5046d52ae0b88292a95313947f554a789ca52962ea83f4a9471acc08f83d6a94308e4a4fc6d7293b235c414549b8d5e1b5aa4cd18b28c5525e1e083c3292b016c13454938cce1a4aa48c3b70e82232aa47c7cf2687082c9a1548d845608a4180548b894213eaa44c7dd26ad521e3ec85ff0d3d1afe36186bea90b1d043b45483864204cc35c833ea7a700a494693d2a90346a418282b504ba168aa3fc6f10a0e1c62a3ec66709161a52402c805027951ee0f8853aa73303649cc48b18f461ec434f48ab8132023c2284899819e22c44558899117a11a43c89462a34b080409591a4a8f306743ad8536a7e71f0c9f9547781b603740145475831e0634a39c07b00ea00a2a38d303079551be0c1946d8e820de2a35c7c30a82125aa34c7d128c54ebe1068483275d518e10684890af5515e10d9460a8ab0a849c251f78436037c8fb943923514aa62a781aaa3ef086c06f92a90126515ca2a822b079e1e8c1c5839f058a16442cd946323ed519e2a78c28a8cb0a047d854638082016ca2c9248a8c31f6c1e7545f9f660a0c862545d9d2e41e41428fa0a8b704ac0145459a30e00a418c835ca8af0e2c1cf936aa8ab086c1e783bd2552024c1cf80df0f4a0c141c582c50102166c12d87a7045602e4014812128a746140ba54518a92151c6984baf890e11ec5d7544f841206142a192fba5f615da9d1c2092745513678882d11f61512e78182d11f4151262f58c30a3c31b448f05447a88e31d42a18b8aa88f15042a78b82a5ab17b496a54459f5a42ec1688f0ca887059427d54418e7e4caaa1fcfb522e24322a1ec6f10e3904ae097812b040150ee9a48159065a05e2a1cc7a5079d50de75483ff213550d61df8191040150ce0c9843d0a7150c63d087550eb246042d1542f8f9a18c439f85410ed150b605d8108a5ff083c43892fea8571a0c0758476a8530b2c6dc435182a60d42a13c2a1267150961bd941f22f1508e150874903164bfca10c37b283f219c439541d8126210e30d82c2907f199c15082d5107e210c8ff887705e60754983541ba4020bcaa0cc2c3012e024c0855417841e4bfaa0ac2a105aa20fc42191ff10ee0bcc3c89178967f2cfc5ac847f1a352cfe244847b167d504e0538edaa7b31d249ec53a383061d242a1837b27b606aa305c8cb2745182630485870c15504606782050906503e9c3940da31603eaa05c0e704c60c12a04c0410189501e0288256a7d71a0c9f5540585fe07e41b054038c460b12a00c73f0ed14ffe9ed81a8a7f3152c9fc53fd9132230a9fdc16509f14fe691692b9241d4fde0ad84f8a7eb152c90853f38aee4ae43b341e38542078a9f8c29f25994cae3e1932aa7df4a3418253ed87ba0f6c29a53eb81d60c129ecc2a124364f641bd43518df20d429f4c475246e4b3221fc43f033614e29d3c6650ff6200444a88e3274d4f9621b93e4a4e31f041028631014e49c29bad375112d4f9e0cb8200a7cb1e843d293e38a724f860f98834a7bf0f3c9e6c7a30f4a4f329eed33b03554f6e409886aa7b3219c42352118c6212343e1920f26de230c3ca9210a7af011c31f53d5808e03129e9c2b323514f461db88650fda0de40a6830906b94f3e0c28520a79707cc29c47eb84b20c0417f87b12795172623484670b921fac21953cd84b20c149e5c1f906bd4f262f0806707e94b3607592cca78f1fa441d53b7a76e0a4a9e2c0bb020d4f0e021805900514f0695c8576a77f07cc086531d8e9e4c729dec6530d454eee0ac8178a5eb083c97a53b981b6042a9dbc10d053a03742fa82710b461c148f753b5916a22fa9d9d17903564ec64098878a75f033c07d53ad8faa194c39d53ab82b613ea9d4c18d031e00a29d3c469080e1a529d2c52109661d8a9d1c8d90d254e862f78071258d4e5633380cd117a230c8ff87ff11be486c9ca80faa73f1fe446a539d8f8a4d0a9cdc7030f754e6633884668d7f1afc3dd53978ce20bca9cac2cf0d254e4e43c88c50af51fae3f5881ea72300e4056538f819a199c938538d8f8a45e29c5c2050cde4e1a9c4c0cd01f54e1e2a787c3092d47c646188df0ffe22f48ff80cd0cce47c4481827f01f94e160c1874106f54e0e30d82c0a33315b48cc53818f8a4df29bfc7dd0d494df68bc876926f723a4439488b9116230a9bcc147028600a29bbc2a106f54dd645784e2a6e7064c98e5371a5ba) (q (ReplayFast.packedGroup 6 0x4dce2ac93729177087c45d555b808a556aa0ec2e12839352609a8d48aadf038492c556d83ce07cc085556b8806103c7e4556993ae11ec4ef419183220e22a89c5b9099e544aab3c43b01ca11caa90c5ab007e54829fdc70b27f555962de872f24d9558e2e885d30f75545e13a9516a6df153c9b75561852616fc14d555f8126023c8d4555d892e4ff4234555b8522481aaacc1930a6d2ce659c848908fe345a59ccb5108f62ce2aabc7b10f5a1b1c93555558b2a16343004b3d8ea62cf2761c06507e13ae675c8411080a43d275ccec307f23ae268cc1f103d2073a59ec193093a156429b4b3b967a2cec23f848b1a312cee59e8b3b08fa2d5aa32c61d0885456630a85bb0b452cf6244848708f62cf28a2c5d907e544ee03082009f07097c1af4ecf850e5192763c47f19e13afe26684d31f053aee89d8ebb1d9e102c7634ebba2763afc75b84031d7544ee8a28ecf22763b1a8a2cebf1d6944ee767841d21e13b1e763910c9d9f1044767513787fa103c7ec50fba1f60ff41fc9158a1f74514207913aa1f343ec87e876121ed3b3e20b83ff226d3b1e20e840521f13afe7638ecf07fa3afa763c40f07f23b1aaa9c2910756481aaa8c56f01c20802aa7c5430aed50f6282943caa9b158c2b38d3ca68f1994067887910ee200444d88df268e03f2aa5c67b0b4555263d68834a81b0334246940d241d4ece10487d1276545de3e89176aa8f18c43e08692aa8b033c242866508d1550e35d86eaaa83024c162553f8f4a1eb43c54915842e2454a3993e78ad64f9aa9ec7db26ad1a5e070821b0d2d4f1610993c4aa7719949185539830a54c2a9bc4ff12264ed42ba5535841206a2a99c20d090651aaa98c2090355034e10392ea8157033c06987f3015550f63e4943ca9471abc18944d989b2528aa97c1c701260b749ea51b7807646dc11b552d823252b25d8cbb1176554ae6898d2d09062d22a94c28b0105549e0e393d4aa4b1ab408c85ab007a12f4a59549da93a08daa91c4bb1c9154861418236a31b024c1614d9b841a46326a4c3371b352f365e68d490a86353aa8dd51b1c05547e30d82c4aa37105c1fe840f1c8a53d46ba4da7841e1f441e591ed2041357e7018da708063694a7a841d1abd4d9e24180cf041a4d9c07e55158a36146493c550d8c361972a81d2d10d2553ee051844e919b1c6447a88cca4cb499439054f7a52e0f7a40bc8af102d223635786d88867223421954f58ada15bc5dc47e78fce220aa78c59909595396a8183dea9c7027c3128442a99b1e1c2af54c5807a53da06bc0190189034e06980d70fc1510e2b6856b1ce1506e01f94f4a52b04f494a86d8a72f0d741af831b26fb09842d1537b81b24e5a98cc1490abd4bb61049209092d4a4e06c8671283548c63e6848d241e48269688694a32302f49a6512ba5da21da73fd37b0ecd39de2b6856b1ceb049c2534e7187ba48225dcc05d07e12ec65dc8541176139a63e2873f26f939862d894fa9c4f08a411382949c431f6439c4e0d822e1abc09e912b0629095602a82549b6f0b4445d4db5a39236c6044860f299936b61be92369b531d3c2994d9f85d60e4c1634d9d832614ea65fc611059e48c2624c70b288510c6044860f232210c25f9c037006239fa344c525249918de415888507a700fc2dc83de854b1f4424b42a385d20efc1de94c4849b37946dc8e3f1b12377c12685b9007e373415182a507a6133c26684b5098236c46db8da91b5a16f435c872f0dd61d7c3c28d9f1b6a09d41668611263208da1e9c24d05460a946e683bf07820ef46cb84bd0992134c1e98e771ce2398473485bd0d721cbc37583ad075e1e147108e7506860b346248c4b16ee314c1b982070f964eca1e9c4c9097a38046fb94e51bf50a966cb8117099e134c15281cd1bfd0a966e682790b7200fc11b882711a6208c08783bf07820ef415283b30ebe38243c387851c4239d41a182cd0c2218dc6248c4b16ee1a241b9830f840e4eca152c5e50f721ea4174869f1bc2373412483c1077a0d0c14a830f17e62d945fd8373040e1f3c9d9424d849a0a8e6e9824f85ba52da126cddf1b2e09346ce8e08849b045c2dc803f07a6373411083bf07861abca7188bb046e0b2465f824d049e092c64382a3054a4a4a6cece0d1b3a16e401f95151b9a32fc1a18d9e9c1b16e401f8dcd077e0ef4a8d8e0d022e53c465f83431c4e1e14a864cbf877e0f041e18cbf19020a8462654f185d23812706c5b9007e3734a788e0c8933047c24c551d8b7200fc11c551b859a54662dc9513807e544a24cc6b30931545e1a1836caa2b0b24a89d4e3047118f6308863caa2321ec47c4821862a215c410550f8f960f2aa86c3b3034204fe09f9501900e220c1ef54c38b6a00f4a61888707bd530e08b950091d7530c475550b8b1254262cc86eaa73b082c9ce55078baa532aa82c581062538fe71f832b1b71540e4439501901604f2a7fc03d09a60464a7bc13d100e220c8e04e3fa9ee16e42db832f1c7d53f63088638a9f70f7c4408638a9ef0cb46cb8de11bca52eca7b94f9897a37daa7bcdcd007e53c2a7ad4e3046953c613a94f0a9e7382425d8df6a9e3538c11b4d679b9a09d413b8d66a9df1c4c36b54ed86521aa436b54e3a98620aa9cfc2331bd7477431c4dcd9b9a4e7ca698deb080637c29cfd4e31c0102b6056939f2345) (ReplayFast.packedGroup 6 0xd94390569f841a1f242449264ad3b11ec5a04ec79d8e2cc2b04c7ad0f625822b4dc1832be15a663df8d0cad2f0f6c2285695826231229bac54f26e9222e3dc87b70252573a211c88b08455a4e1fa8472ac7b0f64b1e56918bb20fdab1ec3db2c7a5a3e07084728e431f2c390568d80c659c2b45c3d90f620a4c89980672ce144ce7c194589d9b187c1634eb99d723b3488483ff22655a262a38d02ad0f16f4b1756858bb20fbaacec1e92b391a162c386848e47589c391564983d25922b41c2eb07320b1ab40c22b044e0baab3fc23b053959f605e8108acf717442ed82968d0b1624342563d8b2a58f2b38c7b90f5a1edc3d29670acf31ee43db96778122023c10055a98f721edc17c82fb2b51473e3dc87b72cca582c8e74afb95fe11ec57d55d780c20fca271c6f107c6575c27156758c3e0b0ab39c09b040159c69238270aca74614b298028acdf0ce43c5566d86560e228abc47b14b944d68ab83fd22694efe0f393beacd707cc1c455b7845608b453395b7147d59a62f295f6ac8f07a4b23559580320fcaaa7c5632b2a553ab33c3dd28f22b22af9c54f2be64aa2b32c61f05814dae00c80e726d5598e024863eacc30cac14e565f8dc21b1aa02c22b045208b4a02565988f60f8cb2c857aacbb1744302565b87b61132b2cd3fd26b9595e2448b0cacab00741f9511181b211ec99350fba1f64442b29c14502e958feb1f817aaca308a41138292ac9f1274363564d841a120c2bd490192025444b1644df87c6137ab25d203048e0114084416186ba0d6c0b0826cac9307e4086564783f2042ab22c14d09f5590e328878aac0b1544b02564182f64914b1fc15b0a2558f62cd8684a62b084c98a563b8c2a1972b1cc229045a0d6ab1bc61f231958d6a4887412c6723fc3b356318aa251bc0c193feac5f1744300554b8cfe552ab16c7bf0da21c72b14c2592c5158ae2f59622ac530c6c1ad56218f4a1ec4b10416389ee13cc0b183f2ac4f0f741ec84f2a7bf08b41ee86c50b45231e9ef8259118d27ae4f489eb0b4527864ef89e10b45589618d835cac470d94ac556218dbe1ccab0fc31b269158763a4818b0a4131c6b0e8c790a0631c2b0ec50f0a0e31b2b0dcfdf07fe3f4aacfc5eb2b3d561611582292b091c8e8c484f88e3f1c8c3c7871eac330e2c5ea53c1a7823272b0bc193095558560ad851109f1584e0c981ceac231d04b07c6d10ecd5836076820095d308245744b0d88f62c32af8d5f10ae949ce23d850904121534939560b812e0b0ab04c53b03e213eab03c0d9264f054c99356058ece4cee99d81a8a783326c3688c92a6eb4f04a42532787c61be49ba50fba1f644a420190fc884b17c421252a3a6624a8a2adc55b264d580e1be82c0ac031f242bd55ff8c9a1a82939d2730ae957f618b91c6abf705941b055f982a61382afbc06b052d49d693a8496abeb12342408b0cabe747f42bb55f1a3fa54c2af7c38b2bdb0ca419f4c5587163152346c5eb0d1957ae02e8472abd30fe47e955e78f86152c2bb5375a6ea11a27f3d1371fcd57962a78da6abc7096414a5111a1f6444289bd1371f95578628883eeabbf082497555dd8a7214cc0cb9242abb71f342bd55d98f9a15caaebc1df08d1575620b840b1f9156a6ad48200aba700fc1ef55d188fa33c2ac1c7cd2b0615eaae7c12d0401514e2c7858d28a5468e36891a2ab9b06740ca84aaab1b16242c395b92b1a1a12ae5c16506bd57262438b10a27300fc11b510f8a1a1b443914ed19da2443c1ff9138ab8f0834287857b10b3462c07b42558b9e09521a9c85906a506be0c293dd280106b60d681d1035d57162699518ab870fcc07382feaaff56d4033957eab8334cc67d836519a156fe1be833e97f730441b28bfaab7b018c13755ad812256b2addc5570f1556e606f9298ab6f06741c455b580ce09b2679ccf308f63422ad1c0e32b451c861e595110e4156ce0e680c4ab5307ccad482feab63019427683f4ab5f3d9c75f8f8881af003c06b55ad836e03127ecc3fb1fb1566e107959aab1b038494c4e8fab1a3a3aad5c7a50f621b9c2fe8732ab4b56945ec488b911615ea346c7c70d1956a61c1809b26d5569e1c182c4ab4b0f8c5ee55a381260bfaad0c3e309c5567e2f88be0ab3b07e4082559b8fa256669c9916aab2f086c1e755958e924ab2ac9c0210189499628792650af5564612c91deab1f554406f8684ab1b0ffc7f1558b8de61c82957d2af2381562602e923c98c7120c6315587842e042a346c6f30d1a1c8447a88dcab0b037c17f55839186237c346557daafa2f82ac0c05d07e555fe3419144aafb17ac5f1557b822e528aa77c2f9058106360c68132a68f122c9a3539f8b664e7a9e9d48d27a552069199480a8631eb4a1853a788fa4e9a41ec2cf107947be2cf91ee8b5316a4a7755378a7e54daa20c5412881226623f8898916f00ec45b48458cce2112abcd44d21894aa610492a8a67f1f3c99f534584164d128f2c50523c9472ea4b91caa2b317448ac554f8412553aa06c20d281954e62a195389b6f00ec11b421f843e36daabbc03907bd468e2d891a2a9ab0eeca6a54518a865142973c47d25cd4d2e106934aa5af151c96b5575851e5592ab9c7dd079d3e0e0b08f82aaa70114aa94bf3807e2fcaa45c703291550ce2ac9432aae3081c9c6538784124e1a98ec5572639)))) (q (q (ReplayFast.packedGroup 6 0x1ec40b897592eb619d433b864b2b024f7cb61575ba4823a548ba81712eb208b43c4807500f605ac10b87b90f5a5d6cab6810b2aa2036c06f963d0052113c098853728c95d6e9208e9522ea5c440b8975900ea01ec0b582172d8e1ec4080967925be0f741ec96c2aeb31e1419f57578bb655fcb6757118d325c42baac58b0dd20cfc1cb96b8aea70ff4836575184f24022ba7d0712e9b41e4207906aae9717642d14f9385a23e4aba4d2df067d45d6022973ea2e7428c826c3f921293c4e8b9973522ea0b2c7894fe9ae824262790cee3209a3c841658fe8ae8f4accba2c4c709923d4a7cacc4d0496310277acef505a20b3c7ca4ef59dea0b3476f5057a0623c2447b8fa89fef2adc5618491154d3ca67fb90571e515d0e284850d159d5d0602e9144ae3f3eb485c8279202533de67c8ba10a8633da79cc5ef2b053cbe79e8f39081e3cbc7c4571b8bb211acac0525b80b65c928b1c09d0a62067a78cc4bf1e313e268b184bd1f113cbe25d84d31e5e09e47bd4f399e7a3f3479c8279222e44a279acf2f2e3e3cd2797c4bb09a63cba79ccf2d1e7209e47b35225ae36489492d573f8b86091ab9ed73d1ea613347a1573d89a2133c847573b9f52429c13c900eaa4b405c80d8f37201654948084ef99df23c5ab9cc8d50af94136771904cae670d945fb55d9ae66336e1b1836919b5540e3e695032bb15cde2ed826aa5a71f349698692a08b3a5c83c827f20113e662e885bf0c093be67c982cf1db93b8e77182cd1df13b8e77182cf1f313f165eb8be306ca2f4a78bcfc51e2e0b2c8225735a2e60b348ba56d1ada24c1ab99cd0b06ce331ab98cc0f17f20d94619572f841e08245b4572d899a0f7ab95c5f10bde34cab68d2e12da1536604694d8ae533d3c83288ef217d3a5674a81089eb731a4633848118bd3d5e8c28fd09eab3d547ad84bb1ead312e1b483671895270e1408e90934f270c4d3836513595c9e2d885ab1fed449e2d685b30b72449ab92c5db04d95c8e86484d31ea148d691a85b70b72423ab90c4f10a7543b6b9084d3097a43b2b90d0e7097e438ab8fc4bd1fd949865b5926118155c761668f3eae2740d416690baa8bb42f42698f4aa567423c84384cb1e850a161428ea72e263a12142c28525663e32142c28504ee405a767d45d1d9e3a9c1418e84ae37496c25f84d321095c4e14282791d211b6635686d89f9b3f3479684bf1fad3a561d68e94abc33aa474282cd1d25563637286069d2b5c24ac686770ba2490474a86072bc25bfeb7f90832e363a62b7fd6ff2e360fe474d56ffadfe3a7aaf0d7172d521744af04e95ae12490405c97132b1a19e4b1b85d10f721eb43d287b10b1a163c37485f90f165c5c22396a9042e4a64b6b92a328ee5b0c0888131024e3a54b80971b880a104483f571986d21c82ac6d7090ba24904ac68604ae2f5c5c20d840d1d315c5e74f841521055c5685482cd2061597e2d183f500520c84250965eae27194492097092e231744b87c5bb0c095c3684595191f615c26b84970b9d3e429c20b9082ae135c24207841d1d315c26753841121155b5eb2493bf021a5544aeb56c3a756144a5fdcbfb186d5abe4d889b71382142c4d889b713564a144b4529dadae42e282bc2cb20ad4906040929d2c924902b54d0a31d461044843568b8f4a1ec4b61567ba30a05f296fc22d2d5d4a76040810901024a7419b96491fa13a567558e951d023a4c74e8e991d363a4411291c1007a0f5404692dea53b56e4b3d80b901621ec414e829304525a2c2ff963d277e44cc10b929cad1708a405880b92d1608a43d88513042e58fcb54814509f60f74a3b810cad5b1b14b564231810e0b2c1184e8380763a0ab83c5b3046d5c1610b963eae071e1c19f56f18b6205fab6cd6f12db15c0674f90832dff0ffc84856fda0d641b41ff8e96a86f50dc84656fb9f520b4478456d9a11a426c1fc90a8a1335b64b7d909907f6422ab7dc407082641fab7cc2412def1ba42e356f59d4e105484556f39f6240e416690c4ade340bc1fc96efa05a0b347d1502f9f4a0b3481754198c3e5062b67d6ed2d9e422c1fc9098addb420c84883fd214d59be3d687a52cdd5bae3e69208ad370824b4d512b8f9e44ac98456e983060c3ab73c227047e00a2b49c67f2cf202540ad9692ac7f58fc0ba56e590d221249bd471f8f961c7c1e556e38256129ab70c2a126f55b7eaed85eb24115b762f58694adb71ec42ec81632d093de67bc84bb1ec957460c285432a6933ce67984872ba15afeb5f8a5eadb342e484a83fd210d597e3d687b12cbd5b5e2079086adab1f3c1e556d39e221c4c78a56d18f9e1a4a912d2251e915b3e201840f20fd5b362439582a6e31f349b856cb841e5b263e8857b23da505ab63c7a50f625b163728732ad871b9439a56c1886e11ca347c7cf0d1e58969709306a72f58e49cb537dac720594ae5962526f95afe4ec8aa313fe20fc52356bd865a0132b5dc0bd08a14cee3a0818326761da2b5cc88b0651482e9c3920b27095ade11e807f05395ad6368850b0a964fca38fd5110e3d5ace32a968080ab015412b56998f965a62b58c20f0af55abe4458028ad1b0a7414a807904e14a763dc87b72d1a4a74138485990b2125ab56c13109555aaeaeb84faad530564b4656a782924912b52c55f08995a8e09a833eabdb0e4caf656a18de6) (ReplayFast.packedGroup 6 0x16942a98d8d05a25474a8c8db1099a134c7218e4f0d12368a2a9c5650ac6371447d887f1106466c45c842d1c86111c72787610aa5371626981711b4536562df85872b1253242728d951b8a37242698e529b9300fc2c394c909ca0174ad888fb10fe221c8cd882d085a395c2368dc91b1e087c729c1711b5537266ac858f0b1a15942b18041012a00a40b993e71a4d36562d285650ace12ec35684951146220c1ef91c1007e05c46ca4d818b7e16ec2d285870aca159c7298dc91b0239bca64803f09ca399c25d86ad07be5ee69608494af6f023c04a8834885b15a42b2860f08595ed61418db6885f022421742ad824e00a2045c83901160ab40c387e08d671acc18957b385b6210abd8c5290956129c38193f6af5f19942a6848125d95dde2889776af5b153c9a557ab8f9a125aa94c04500b654a2bd4d66529b620d2bd3c6dd0dc6552abd2c3c10e021eea05bc645016d5bae3e796ea9d1b019c746561b8bf217cc2d155d58dfe1cca8b6d16d04e13a2674495d52c353a362f083f29d133a3474383fd1d11500e38384f8870b0e14a01579f8cf246b4bcf8300af4716442c486069d370fec74d54a18b6e52829ffc18327fe4e12bd0c01901c609bc8d646bd8d821af43dd51198e061eec36084fa9ed33da489184b922315e7e07182c4af3b48f42ea95d700ce46b2bcdc5d704dd45ee8bd837aaf331efc3a0938522f61d9abcbc6b70d6a1eeabcac205014e06aabc9c73f0a8a1d8a992c20b08fe4c92bc8c7d90e754b2e06c92caaf1f19c41258902af1b16ec3004de39bc637848df55998f9e083c2439598af171bf437d85a2af131f6c95557878fb24a3c37d86dd0e655e1633284850d254b1e10580cf0f9e199424292c6af071c04ac8577d8f9a5df2bc0c7d30f155dfe3e3848d2efa230446188f511be1c643cc8694aefb0834246857aaef7073c051824caef313c403283f4aeef1bfc27c56eb8cce033474a4ea3add63a8c85c8417210d5bd685e90c30982423ab75d6f5083e104c74c557fadd655fc141827d1f195dd625b8f52aee7186422157718bba1eeabb7d5630c015db6ba78608aed70ffc8475769a0f61d8483e44e38a0e138abb3d3c9060a1a0cb425765828e050c1e1928d0402063c9bc5763a91a00a4946805b06095d861148306aebf005400e8082aebb082cb68575b87b61152babc06107e15d561059178aea717aca3e56dd84161f3c9a3917891bb1f1cb6e44e38cca1f1c2f5869511ba238c45784e2a907167ca4144e39136138aa41c5a1290600a2a84c5c12a121972ba8d6bf08e15d3e149974b8bae1802ba3d6ff0baa18027c4cf8922514aceba3945d256559562cb9654ab431bc428395a0ae93164caeb573dae7a422486184d31e995d0e2679084ae4f161c2c8865cae3f020c02b805d08ed5bc6242948eadd741e4ba88fa0adbf0fbcb5fc3f500c220d2b5cc05d01055abe61385eb18495a66858908b097a3d3ab49d089215e12f47a6568b840a029c0d756798f8e121cb6f565f8bde1a529c9c7cb041e45ac2879392ac7b1eb43d086a2ac5317e42f991f8a84b0a843e786672c520bcc0ea81db284958a642391ff10ce21c41bd81d1260d587e9bd93991136212aae5c5f50bf647e2a96c5ff02831f64352413b8b7212f4a9640038282000c09d55b58baa1812976c7cd25d9434608c811721a1563e2e894e6ab1b0f64ba5552585f2496a5d1c54d0a7e2e8aa8acd431a9e15245e254ef9e220b2c81c46e9875a1ba2a11c20f2845479629f91e4a91716e4b9354338c525bc2a0cc7c92d314e863829628a6bb19c49ae529f8c3e53ba945c7052c3d156e3a7855aa4c31c2cae552418bc256d28d2c15f29153fa63ab943290431594a8a40ab87b24692042c0850155089611288209d2b122c9d04c65a0f25d4c83546e99d2a49043dc87b70f621ba4b458c650ba2556c30486070cf216342c7925b23be085c03d8fe902025d54058812128e53fa610b9647021605e40a2947698cb3a5403a95251d2a01d437496930d42040c080804124821ec40588c652dee3fa4341867b0cfe4264b1e971b2992597c96f844d24561684b81855724993196113833725164a7a374d693248249842e886e9072e3a54aad821702d605c4b3c958f0cee19e4a0c8c648dd31ba4ac64c65aab63c4c3d8925b23be5d040b884fd0cbe0cfcb5785110952489462f8c41189a319c8888c64ad5f17443d886070b160ca409896c2ab1f3a54aad816b02e259e410b85d1248218142c487b92ada563c08556799d2a01d403d82170ba249043d881012cf25abc33c925b23be5d5430386e5067e0e5cb5c859f25bd5abe2e886090c0a1b942c69748acdf5bacaed526189fa3a540b581712e9e498403a9525842e5492abfd01704ea3ec2a92c10b2d9e03848a252619d2a01d403d82172d260e8c92087b90f5a1edc3d287b1020259e4100957f044e0cacb379203251600a4a3a835d0a7a1694374812b23964894930952521163d3c83290c7007a52d2a92c27d0be25492abfce952d26040403a807b042e5b3c1ec971b25be5c0c22645db8bb655fab49c6511d2a5d6c9209711042e3fa498292411d2a0e8c8ba97112d8e5d6c31497571fd21a0cb1e807500f6085c05181012d264b7cbac8149028a00a41cb96bf2d5e5d0cb8f5757a4825d5abadd2412e225b1c74a91750c2a)) (q (ReplayFast.packedGroup 6 0x159c2b185571a7d02ae70b8e1d092a154c0eb85670ac602ac7298cd715662ac42898ce91b2a1ec43d6867f0cee552c6ce853b1a761b1c5dd81f103e6122c1848473169e58c4a6481351fa1365641a847103e603a429d83f50f561e842ea873299af12540558e0b0aa6387470b86d10ac6368c1ec8cd71b9e36fa66bce1d1c2e382c36884950156368c3d68d950a7611bc3dc83eb09da158c2458cd7020e373e2888ace820f065c0cd81e707b200a405c8915020d365633b85630a22353266bc5630a222d62055ce0b0aa6360424a8e1d1c2e36542b183dd0156139424e84712d1e19dcaa5895909162b2a055c5670ac602ac238968f0cee2d3c2458d3a8157158c2b3851309524a1c66b93c90156175470a8e2506863742055c5670ac62ac4294856107ea003c00c8061106a4a9c3dc8d3b0156122c10b8b4e9b2b075c2b38563261a365429a83dd1cae13949e485d51562144c67494cb2ef235c439491df2d4e14e49288cd7177604d42a896311c460d0c6e74e5788e211cc3d693ca8a6b14cc29a87ad27c1385e2b485630ace34547058e1d1c2e347436885111a35394e0ce93589c2f12546c085531c16155c2b185690e9e2a1c2b38d1509fa1e6c2b081d70a6614e4273849d03ea144470b8d1b074633c4b50872119960da49308c1904c247cc3004e1d8ad2158c68885670ac634846c28e1d092a154c2b18e5195362a7c6988dbf0e9e552c24e8e4f8aae14ca70ec5650ac6349c2b485631a22154c24a8e1d0ac6393c23883d9153636fa727c6770f5a1ec42a984951c3a1e5c3c9856315362a7c696954b091612745a396090a66367429d86c701c20fac29e8bb303ce066c0ce830925be3394a3780b910ca23fc3b4862908a1391e24e954a9c3b159c2b18d209b7f11c441a84e507d207cc6b8853a9b4758242384d718ea61d5c2d14d698cee20d224ac5690ace12546b88da2892b38746b48da3086e10f424a85531c1615a42b08563150a346c3988d111c8e35746df8e399cc612ec71c4dbf87b636fa723c5690ac6368c21b8d691a36344470e8731150a10f41ed85531c16158426684b71aae38c46dfc52f093a36fa70ecda3086e12546c08e171c1535a66d18437092a36047058d691c2f15a42b18d951a2135a62a983db1b4610f42b18569086e2a146d8870d092a36047058e171a3a1d3c1d18cf11c8e5b0c24e85a31ad218243ea96429ad3158c2b48a851b624df42fa8ccb16760d940408e1d080a35a2723c4fd0ad2075c2b18e8d23be5a846654e438faa1eea70bc563086e15a43688d109b4712546c08e0b0aca158c6d18d951a4d371672883f91c75368e2b285631a4e158c2b28e0b1b4635143688d470ad2345c24a83db09fa36042a983a31a0637146a1962f0c02122c2ea8b511b8f038423b4dc58ac6159455e879b03ae19443ea878b2b965c646174da38a2235da6cace73099a38ea6bbc5650ace158c69c44958aca159c2b184951a7215a42b38d718ac610dc68a4495892a379a6acd62f0c02175423b44959b8a36546b88495013a110c1ed8e0b0aca158c693841109a612ec6ac84e51aed356620883f903e6391c09784770cee15942b18d43157a36042a983f91ab135c66e28e0b0aca158c6b884111a4e134c25d8d779ca635da6c7c7b108d613ea6b8c5531b0237142b485650ac6345c0f584e508ee19dc55e83db2a9646946a1956707f210446acc48b1ca235c45a880772cb912566e285690aca158c68b849509ca35640ff87b908ed35666e2849509d213941ed8e0b0aca15842b1820101322af469384d30ac20fe42088da31ae2049c9e14495892a37146ca83db1b02154c70585690aca15842b184471b0a12ec7328d591b1e2af468b8db10876371c27d9189008656746bb80f116a1371e276846d040136162b288a38ac6349a24ace0b0b6a111c6e384bb092a228c44191c107be00e46c24dc79b8a382c2b285631b56134c6934dc59b2a36042a98e0b1b8a371a6e4c4111afd3716295852507b615a42b085630aae10dc5428d111a3a134c25d86d11cca35646d58d1b1b6237126e3c52b0a4a36541ed8d810aa6382c2b485610ac6155c21b8e3b1aae38c45428d111a3a12fc6d886d11b42346c6e2c32d0e621b1c6dfd5630b4536c62e987030b45365621e8d949b5f1f543514d958ad215942b184391a2d364602480c49b03103c6f34d61880638a2309c41d1ad910d630c85a2811b15a42b2808d0c2610d26adc2ed29a122ee109810a914f11b4aeb45538aa6382a217c5690aca10ba24ac5650ace1ab424a45538b0e154c45d8411081e10341fc8d7f1cda3944a6484e51cca159c356856509761254453880b02e236cc01e94e89177154c2c38e3b0806107420c8e291ada38d4a6484e51c62158c0b885111b42385c25f87131a5d1a2604a80288aa7379c2df858f0b1a162c2d28561082210341fc8d810aa635ec7258d5b1b8e562402e803f0d12397c45d83df238213346d7924d1cd6010c0938529005203948e148bb80ba163c2c6887f110e466c416842d1cb211b445d8daf0086049c21d80289177356c2c7858d0ac2087c45d8d910592010404a887d28b5154e2df858b0b0e154c6b08d71007e1a246bb84e507ea363600d92428d1315942b386888aa716fc2b285671b2a36fc01f85531c8e1a2625d86ad2f7223ea2a9c03f0b16) (q (ReplayFast.packedGroup 6 0x1ae448288ff11ea21946a98bbb086e112c29d8e5303e633a4953933b28de34ec21784c91aff17ac38c4d538d6e15942b185671aa531b601385670ac6335c69f85651a7201dc364879703ba075c63685bd249634ec29e84370ab211445dd8d61814632be9ee922c98db14f45a7870d00ee335c01385670ac634fc2b28d390d921e5c37586b70d7210dc98b85590a76394c6578bbb03e633a49538d3b2f3248b4150890918da21ecab8839f1a01335e2b285630ace009c69c80770aae15942b185671a721d3c21b95dd0d7214d25a7c567004e158c66b8bbb2a9a01dc3728d3f0aa2159c2b180770dca34fc364879703ba1e4c3b3890711fe2424409886510f655c4680839f071631b4674979528aa2d3c8fb8cae99af158c01385672a9a159469c80770d921e5c0eb87930dca34fcbc48d0119ae355e4848d5590f645e26a9d3731a71335e3b387650a7a18a424ac437089902362ea94c8804f009c0fc81ff01c2023424a80770aca15842b18abf157a2d446a286ff0916350c33b97970f76335c397869d0b82185c2d183e90869335e37f84f70956004c33b818f1ada17fcb8f44958aca158c046802701c22d4403b848b1a8619dc24a86138b8216f434e449583fe158403b85650ac603845a8848b1a8619dcbcb870d25f21baa091c1231b9238ea235c3cb2a221c6a216c7ab09de154a046c02703fe158403b808d2f2e03ac07280e103f207cc2b18437263a11c41ec83e9085a144437f87bb09ee1d5c293844d0b82168c4ac818f1ada122c6ca8aca885b01dc37585a50b1217142e085bd1c52139472982c719ae11ac7168e3b1b763764216868b059a466c46894fc88d7103c2088e651afe12f40b88db2811b009c0fc80770f6211bc27c808d0e5e10d2046c7b1004e07e423784fb00ee1ae40f9931d1aa61baa013c02722fa125401396c107d6139403b86130f5a11ac29d8197033614d41ec8557011a00a40a58df91b3212f46f346138a221252091c40f0c2502362c785a10dd5009e0468027106a11cc33b867b00ee15942b18abd1a86563424585c50b8216f45a88451089a02ecb7b855e804f0f6c046849500ee048c25584e5004e11dcaa58d538b7a10d2450c5bd0dd51c7e33f83e908ed10d66e2840f1ac1048e24a808d114213f403b86c90aca075c2b18d4502460ef41e08d571a06336420783650e3d048e03b808d0ac6159455e815b1b1e11dc1f48435092a13ac1ed85610f7618842d185bd0d3a350c24585eb16a238ec732843b042e104425e91991afe36cc091947291430f6c03b85650ac62af4450847707d210e437385a291432af41ed86e72a95023604680770d721aec2b285610ac6056c6c79797078237346a98cd906863552046c49508ea20d433b80770b16563c2b28563011a350a24dc0770d721aec35488a0811b01dc35c86bb0d522284345840f1c1e0234217c5650ace38b47188d8b023e126c8cb842e811b15942b38d931c5a38c46ec811f0936465c0464d93a83a381a450c5650ace396c70a8e65023e126c450888f085a02342178e791bba50746c9449580ee125470e87b11c6a38e635c922a9c6b1ec4b1380771c6a3894aa54e1d892a01dc2b0883508ee38741f48e351c4a0f6c0554e358aca158c55e443587b6170421a4495892a45f270ed7970d721ad40fd84f6892b38a403b84950d721ec4b13867b0cfe38742d14e2980ee38962de818e9c4716f42e08cd79c7a103c73c44958f62335c24a4e1d8f5a38740f884372e4211ca70ec6770cf61ee43d880770ac613e427b846b1596122c4ac82172aa214a4227844d017a1e1432e4e178b26165c1f48daa9c17065c0144dfd8fa61cd26e8c43d0aae191c2264dcf893a1c0c0b14dabaa9611c423b844103f2500c2d14da19b4238d41fc8e4a9b4310042068e2880ef01dc2068de680ef01dc6fe4d958fb217fc3dd975f1ae135ee3d286770e6a58ba6b6cd6d1c6a10446bd4d6d883610346b64d8183e207e4aa4853a99af1eb4235947b09ed222e8be855383e611b429d449589ea13cc0fc87b108ed063e6c08e6d081a38ea055c4390b4501de2b485650ace158c24a80ab1a72345c03b84e508e25a3c33b8b510916350a03bc4950ad215942b180ab1a2e2af42b38d39157e38742a98e0b0ac2041c27583eb07d201dc41a81ff01c203945a8848b1a86063c66b91f91c85063e0c7888b1c62134c6d5488b897636520c7c5650ac62af455f937880ef158c0558565092a159c69c85691a2e041c1f483eb09da13ac23a8abd157e38742a98e0b0f5a1ee433b954b08de350c363848b16a2373caa8888b1b422ef49d4818f278a01140218077266230bcada8f2e9b4315942b180ab0ad2345c33b8d4309162d4470e8e0b034236826e7c2131b431ba466bc5650ac62ef46a3855f0aa238e2083c47108e61ec40fc84fa8157385c24a85530ace158c055810707ba335c6d08d3f15a6391a6d0ce17092a36842ab8e569b43125470b80ab020e335c33b867f0f72159c2b184e5299634ec2458b4f042e5b5a66bc5670ac620d423881f309ca4c7469f41078156385c24a85530ac6335c6d183d9020e20d46df81f315a61d3c29d4107892a1eb429d8e170156335c6d1846f0f720fac27685350ac63684245855716b62b4c0834da1892a385c33b80ab0a6a158c2ab8d4e9b2b12fc6d04cd78a6a) (ReplayFast.packedGroup 6 0x58026d9c7d5253536ae1dc86f3119d368e0ac95bc997f1c2cafd483b907632fa6d0d0c91e2a0b3c81e45c58b8a091a6ccc5f92f1536562c9858b0c01364e137919d00be46a26c7c5250955362e39792249b0b1c048ef41af8a9206ba6c0c67707d611da129c2bf01ca5ea2110c10f04421abc08b85850fc2094ca514d7790f2226c2428665019e4db4067848510f221dc40088df01f65e14051862908a535b62b6939a9ac3164c2c586069abb037c6abc21326251bde24296d08deb21942a7874103064e14a489485240a4aa437a86f71079354e2e1829c9a871ab408c94b286ff0dfc19442ad8146034a0eac043055903e607c81d501fd34fe367862f0ec534ee3e281850a920c3a69cc0cf2de1148e24b93b50a45346e98481832841345e33b86a49a2b21044234cf18fba565a676d737233a1a92674c2bf012e59ca66cc27504ee3a5a4e1c9c32011335e37287369997199c3e6977d091a4822658c7cd2efa12349ca4caf840a4d92636c527094922d62d988b4977743b47aa46b3ad5a312208fc11f0d652d3e3d8925b06bd240623e8665264d23e62fb85fd0b4523ce227977308ad23c609384f6916b00dc1688db48ac3158487a48ad8b2e163c30148a38b221624300479d84565d823cdc5ff1c411e5e1e0815d2b9e1c041ae479386320d62390d26b0d3d1c7e77a90471faa0b2c78d471b8fb21a8a353c72f25dd0d4e338960683a7143c3e485f106ce092cac5926511e2074c1a946978dca37f2345c36304964022111c223010e1f82344c56d0ade048a309c5b7293a1b622b0d141097644f22a9d24101d63a3229ac54f04124fca278d77d23da5b5224dc545122511ae2a393ce888322d4456443587861a043dd442fa4d61a920ebc20925f5063e19791c6824717541f740ab8336382a03bc0410d11009e21785670ac615a40138d15031e13ac27e8e8d015601dc0eb81230bca1cbc2ea8d1b0c02477ca448ccb2d4233c2091c5670ac615a40138d15085e063c27684e501562a1c54285651a2e01dc09195810b2610d43d484410e5a2cec37589150aae4da221ac027085e158c2b481232b02164cba085671a2a063c27584e50156159468b80770ac210d4375874f0aae1eec0fa86a6886b009c2b18569031e159c2888d14885f36842b48563004e01dc21780ab0ace345428886eb074633c468d84fd0f36075c21a85e50e42009c2b485650ac6345c0558a870ace34541b28369199630643858dd126f910be35c86b50dbe5b0a0c7c0271ada063cac48da0885b355c3b240ab80ee16f42c38027086a56040914027804e11ac05587a50f4210dc2388835085a13c40f58077067610bc0bc4495978a122c576446b885e02ac01387a50f4201dc21b8835085a07ac0fc8feb02f111063ec87d50dd510be055842f004e1e943d080770e5a4f9421b877908e220d421686eb03d6039427294a90b0e490ca65801328a5077614786088157158c2b28027015611042b38d390e1a1e8c03b879d0f2e07742358cd9238e49841848249092a340c1b48c2f2b2257f419a8cb119da126c5a88903108e219c1bc449b81025c1224ac5630aca009c055870d085e01dc3eb87dd1a8e1bac6a184950b8216f42f58e7888d7158c2b2802701561104386842f00ee0d9468187d71a8e1bac24a8e22888302ac01385650ac611ac24d8d470fae1f5468184411a85126e23580ab093623e443d856503ae158c24a950f1a05125601385650ac61f746a1848b0c622d4434b8c7288d702ac24d88f311d2009c03b86c90f2e15943c98563092a350c23587d70eca351a24ac7d5092a351a24dc0770d921e6c3c9871d08321c6a24ac8f311d21d92235c5650ac6159c69c80ab0e1a009c03b8687091617ac3ef8b510eee038473c871f0b7a1802220c0770d921e6c0eb87930d1611aa055c0271aee10bc3d280770aca158c55f8abd1a8a1cb43ec8d431c52122c5a880e10e3e02ac41a442f885e01dc35c80270f4615942b385631a7248ac2b1842f0aca009c03b879b03ae1cb424a872d0faa1f742208d02892b15942b18d4500ee1ae42c585931a8618042f581231c7639940b88d27097a36ca220cd471a8a13f4693928b19b20d94480442f80ee1ae401387a50f4210dc216c4710aa620d2013c0770f2e075c2b18027085e125429e842d0b161adc35c86b5088211d40838d851b02154c27b88351ca219dc696958f0916126c5a385eb0d1634bc9c0945719f1110601385650ac610dc693442d885e009c2b18535088210b454d86132a9610dc6df46138ac6009c03b84950a6a17042de924b1a5a10dc03b85c10a7a1b243cb81dd03ae158c2ac855708a22ecc6b08d30885b38a421785350882009c2b08563153610b2220c3dd07b60f646d1442daa96385c6d58d710b46110441a81ff085a1eea24ac4950a6b159401388a2892b10bc01380770ac610dc29a8e5707ba1ae41f484e5153612549f18d710b82113224ac0770cf63894ac6442f8ace158c6908027969e1c3401380770aca159c2b18d3919ae10bc3098bbb18da1bac2e0849498db1adc35c95588c27159c2b18d3f0ac215446ae8c6d0cee5e5c30986ea98db159c2b185651a721e5c0ee81d71a7634fc364843729f632ba217c0270ace158c66b8d3f0aca34e45a7870d00ee1b243cd879703ae1e4c29e8c6d0c52537c3b186a90d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1631480a308a1390e42c91f714da456c8ab4e3786fa390a230c3a3241236ac4c08a6d04124c04314915b14ba216406f846108f64c5c3288a710cca3ce44d6844b269911866d5898114da4c048ad8a5d10b206142a182090c5215a41ec83dd08f64c5c2ba88bd1186232446f91490ca229c433287cd2b06484c76291151c6e43dc28e846107c6232c40d8a650dda5912762c54307b2105c1fe80811d8945262a183db22914c065309697014629b41ed844d1b5626042ab8a69030a1534104915b14ba11ec98b95f0a42729c4b2f89aca26b0f6cb5d4dab9aba21624cbc6e9260125f61ed80bb0aba1152497c0c51e25216642c83a310b2484c89a892f0a7a456c9ac8985133a0864ab98997090a19944be8971873e25c24bec7c12a8e236c474838b1b5625f29acc3a110b1484e42c921326b14e6e05192eaa6b30e7c9ac4e4384320564721835ca6db158c2b48a86a6d31ec4180536587b20f7455d93570f4613ea9acd4890342009400b80c50b1a166c32e9696a4270e8c42c495fa58a54e249bca3318922aca497c95b125e257c49b87dd242524de497895f0fba00942cd838b058a4b3c499c1eb079d24be1d0892f0412456c4a5853d0f9a120424b88bd117e22cc474893312c60e7c49b935912860f741ed8e5312ae50bc1c88966a6b31f3429e83dd1b56259c2ab8957129e244c6e489529b5718c4a42493f927e31244a949339b56250c1db87cd0a7a0e84497820922b6252c2408497117e23a440788c5117a19942b482ed07a24d9449988c7127e1bd43798967119e155c3a489569b571f3429e83a1125e08248ad894b0902125c46286650ad24d649b28933118e36ac49f53658bda4bb29acc3dd07b6394c4ab873f0746259a99dc7c90a1e15ca10ac2152ae544d642c83a122694be697c8ad10f9a2b6297cc7c70f922b3289ad2f910b1442e89a910aa5f3009400b92f9073e0312989c9791892262a6d4c3db07ba36a297cc3db089d4bbe3379386a4cb49942a8854f153d49964c4854b1325216642c867924c94b9e0ad84f4a34b1bfcb13515f87b20f7437986f1144631245324859a4ca251c8ad8a5d07b629b4106848325de4cec22a80a310b22754061898122be29e48d2854f117e203c973515fa62e0f6c1ee915f0a864be28afc483041a4c4c2ba4859a4ca29b41ed92ef128e456c52e84832676115401280170592031442c83af14f13da67b48f85097a457a42ccfd514d2028c8ad8a5d0906083406787c30a821cfc42c8071135a521c53a96b514c14cee10683dd0c52195432889d514f21f0c8d288bf11d24cec4c08fd514d2150439f87632216453c25d8a60a677153c99d51a5a70e51ac8d253559faa29a2977d15b14ba251c9328a6d0906083429e92ef0c52195432889d514f21f0c24b88bf11d24cec4c08559280229a299dc20d0f86125c45f880f07b60f74bca968b1cca0604534873d0a754bee2ac8a6914c21b44bc952efa2b629744a38a6d0906083406792ef0aba156453c8a6928d6230c3ff80fd25de49944a392fb00e2521c4d652fb8aba29e4536894722b629742418a610b3e163453a86eb0da242aa977c53d22b629744a3926514da120c106898125f61cec9d687bd14f2125c45f880f25dd4cae6e48a64a64f14f42ba93178a12298297dc98122b629744a3926514da120c1068025002e275406280a725f6521c53a87c9092e4c4e46187ff275d4bee4a3801f002e26b404180711cf94bbe2a783db25de114297ccda914d14bbe05192e7a5d60e4c52052918a1e59e2932ca7122b629744a383d907ba49940358a6d1b8a3aec5328dc92aa9499653892650f9a29b2932c94714e2456c52e8485019e29b410680fd0ffe230c9d3977ca41329a4727c3db07ba1d3c72751f38ab23f528adc68322b5469e520873f1ca629a28d2ca691faa26028cbc3e326aa140c44c515b87b20f6c0758478a28b0f748a0d15b223a12ec8b2513d87ba3722893c3dd0a1214342808ad11b922aca87ac6512cb543b61508fd2a08f1f44a3491ed2ea93fbe33b84709fd71eacb614fd583264fb27e9d3af26c64dea7e3c0eb234d3f0e5148c4915251c862c385930be61c827b5c70106b64a440b04f65916658ca7aad17f27d53cbe10894349e37154c8d44f158422584a77ac18b264139e673c8c330a1a308a73cc50f0a12309a739c15b0a2205e23bed3eb228a0c123b8c77d0ee21eea737c6a30d4a175493b4e6d8bba1c2ca6441d38de6074a735c54d03ad399e1cf82468847143c2f884229ccb153c104932a9cc7177437f94c89cbf19dcba04e5b842e4cba72cc6150c2e1eea728d6772c19392e32c86490b45391e2af88f29bcf379c10c8e438f460f3a71ed2330b46186c8d44e3b8a4a157a71ac6150c364c022e3c6e70b8d318e5898c6318ed38c609891ba9c5b1ae42554e29812e02643134e258f621e9439c4e23a24e522c7ea85a71fa51b8e36e86e30b4538767f787131fe1385e108976502f138567b584c31ec9383e37f84f6885f1f642174df98c3637e2705c7d50d491c467e187111f8d2bd657c836515e9381e14592529bfb1e8c3d886a49bf3547c16080970609379e10c943a9bbb19dcb484dd981be0c126e8c0e11ad137260ad86ff0a2213da6e2c0cf0a064b9c9fe977c9b7f19443514dbb8412150c24b42e18c360b84aa04db5841a) (ReplayFast.packedGroup 6 0xf6c1ee88cb29221cfc7c052fba0563e841658f02a5af16342ca94890c0147b63e1975523da593295dcfaf215e422409d8f4ca4eb5554909c3d92d9d482623d8461152147de3389658919b24dc89e8a791ed617ac466493787b20f7437886f3126d469e1ec83db2d1d3cee06780cd1e75289e1ec83dd144e312453f493f87b20f7449f51a58f9229e41ec83dd0e3a50f43a1c6f30e8527c61ec83dd13e23124501517387b20f7437886f32625457e53c89f8955f2abc6248a2e8e330ff438c51578752003237bc6650ded45262ff8298a24f264c0698a4e9d9707c40bc4a79a24e13f4765915714f245228abc4ff0a0a2aa28a4ca930a162ae2765d12709fa46942818ecaa24f449c54f513d876a0eec0428a0aa2730f8c9ae4f81957e394c5274f778f9e1a527b5c6650cce3cee543915b14153c362ae89929da3456c5004ecba24e2a4a721d3b12ea936ae3338a8a9b531cfc3e2876694f30f641ee92e694eb507ca374a71814e0c3a534ca691f5929b6b898fac94d340d41658f0c83ef07dc3dd4a659f5a09d48094a618b7244e252ec70106b521461a18851023d22460428a0090a321444488054948319543024a23866641824fcd08707b245ca4eac5b9283526b61ec9098930354f40064947806216cc6f58234923f1f0caf9479b8e021e6a470c5b904690ab6156800c91b7199c3328a8d22b6285a2e7c7ab0f421cd202ac5cf00a921661ee8f77223e3e0425e915c8ec708ec14946f58bca1a7a2e5c20d0fa212242bd88c30ffe172c03583d92dfd172e23085cb0faa1bd4328873a8deb15e437a4743947a312455d46f5a47227f22e5d2391521126e05184318c525cd21f2c0a7271103de167866e81b30e8c006401f8cca4a42006ca6d07b200341ed968f14ba11ec04289f901b219c498b8563003e29e41dd83dd1c9e03dc09b8a691302150c1048575117a22543f6846908ce05341f18a65189213ec51186ed0dfe29d43e481d3119626b428e80811d960ffc88341379c9e00942ae80bb11e503de00f8a791c9e29a40c2818b07ca2602006ca6d003e29e409b8da914d203dc0518085001a29c44fc8947019a083446d940d01f6150c3fd898123fe030c90d89d505420f9209bc0f7014600345388947010a27e429e940d14d903de536800d14e2251c04289f9026e14f4a06801f14f203dc2ab8a6881ef251c042800d14e2236c10689f90cce14f496980f70f9a483c9ca801f2462169c21888bd23fe240c2e5921b0c2222cc53c891f07a215748ec89810e8623821f2c39d148104de4a388db041a02144fc800d14e2199cbad8629262e4dc207bc94711b608340068a710f9a02144fc8667019a14f490792312aba230c3ff840b01f9003600f8a7907b619442288947003e29e400b80250936157453086510d0e028c06284610592297400f8a7914da236c2ab8a690aca15744c08185040a14f442c808513f203341dd891f07a20f6499388bd117e230c44a87ed101e1ffc2348467034e03dc1f2842b022604dc035800d2e723b4224dc01f21ea29e200fc49b0ec629b400f89810a7a15049aa449b893618a453683db11b61bd44a348db891a120c538846114b91d8e53687c3010a27e446d8947019a083424b88c30ffe1d8c05180fa8deb1bd422848db8dea1d8e24d86292d2d1bd600f80bb1301126e5308a6d003e260424d8fd514d2150446d88590f86158c6d5808513f20eec37a88cf1196231443788ff092e15cc3b181d10966148237aca6d003e260424d8fd514d2150446d87c31b561bb472192bb0ae5126e42c86f514e229b43e18563003e26046d5808513f20eec1ee853d0ab229a45308f3b25f61d8c53a86c9227a22f445988cb26561bb43ec80850df2126c5118a41062e1ccc2ff8f6aa27b14f46d58a6d0f863cec3b18a6111b60f742b984c70966441a79dca610a7a236c42c8a6d0f86158c6d5808513f20eec48388ff118a232c2b986ed1c8713f427f962714c9236e37a8a7114da11848ab46f594da3cec29e8e430dea02144fc86670f86007c4c08dab0ab229a4530869325a6540c47188db03a221bc47493a4a1c702040844f3b8d0e29b400f89811faa29a42a08e430ebe007c4c0858d0b360f6c05d84551e730eac32e46f587b20f6c24086f49c8702144fc8667128e083424692d2803f007c5364dab87b60f743a091a6803f216400f8a750f7e457c04289f907760f6c1ee85630412153c98b8577117a23144679491234d216604289f907b20f6c32f867108e2297237ad68f14b9007e536854f04121f0c042801f0b2a0f6c1ee8a610dea394c52081830e8244f453284ff0aee4fcc45e88bf10ca203ca379535061204d425f84d3250e438c1388a2306863cea37aca6114da0f74534932b0a9e08243e184ff25ae4ed42bb446187b20f6c7f7408588c221646d591f714f23ce452087411302060c7218a710f82456c52e86650ad2247c17683d122920b2453682090a9e1204bd59275117a22fc4329491101e23a4a3786ed25d61bd408b8035144602149e8514988c221646d591f707663ce623088591b5647dc53c8e4314e21f044c0858d0b360f6c1ee8e5314d206142a4839313aa19743189401120e204c22880a32a6229b2721cdab10b211848fb898114da082497b829f14f20f6c1ee8e43270e482c45f8a41101e394c53494412a72)) (q (ReplayFast.packedGroup 6 0x499406981ad04122a7a0d6c1ad26da034c53e813701ee1efc0f08a01010a355406980f70f7e29e44648577153d07863a08183076e0f6c338890f1216205447481ab1d8a52120d6c0d3026e03dc3df874103060edc1e8915b234e1184500894f154e08140668667035a07844879635102a213443686cf035649f490d82f528de021c01a81130552088440241ad94f246e454f40d38b3e163406c86eb01ee06b43688a790f7e1d043b388ff10ca51bc1848907102614d40d0837107b60cfc11883c501a60ecc05182e508a108c6042800d073e167c2c6859b0b2a282ca2a89e0835b167c2c680d90dd6060c3a080f70f7e1b44bcc8767120e204c48288a914f204d4b0284d5035a49fc1028085001a0cdc53c823102e227e2118c03907b20f341188e8e879b09cc94492d70509036672780d8855b17ac8cf413781ee0f641ee870e81b303dc09b80d9157e0ab44ee83cd157e1d7c2e583a70019172e53c85cb12ad0f363299134855b1f2453c83db0ca2118454182ad12ae11444be844d0146263c29e818303ad0ab653c964d117a23248ff887b2eaa0214b708a0681b304dc07b82ad126e19443a485650faa0dc41db83db089a114429e855d014603643e59127101a4cb446542ad88c20ab41e689890a8629f423d92f501b1124e3d896c322bd0f363288a7912fa253c1d4904700190ab61d7853f01ee47943e484610ca21d242b287d5076e29e41ec83dd079a45cc4c2898b189225e4156808512ea11ae33888cb117a11ec2b942ad8f92408446088bd11ea232cb11865f0de904de07b83d907ba04dc5538acd1586479429f8ab7189228dc06c8a790a4504de97c875f076e03dc53c83d1026e2a5c4938abf03b2158c1568a8322b6469c50389570cce0834246977d1962332c45e93710bce17a446587450e8e4762156c2ad131e0f3606c8a7925090ab6240915714f25ac4464887b079904de97c83b701ee15943a482ad126e2a7c7b588cf0f3e21bc42484930aca4be407b8a9f026e2a7c97c80f72aaa4c5c2f588cd0976443209bc5651ed624dc467886f119623642358f0d13262a1c1ed8137089a256c314978489e31244afc44938b3e16342cd859507b20f6c1ee915b234e282c4ad921b0542278432d8107089a2acc29e8912855b4be407b8a79092613c48d382ad0cca199c53e89fd23ca14fc0428a270a470d946d342ada5f2124c27880f707b20f742918481055a1bbc387c6f10de63f0a377c7490aca0edc53c88cb2a9e22f44c496b122ad0ab697c849309e2148c24091a70e9215941db80f714f214fc2b988bd119604dc8b985eb041229e42b988bf101e0f6cac1862907460ab42284523a34e0edc07b8a7914fa479451386f32a9e04dc4c244f18e9215941db80f707b20f6c1ee894f23ca14fc4a9893f0de613c446588bd26761204083894a89e31994333894b22b624ea249c18b0e9215941db80f714f20834246977d117a124c378953709e1124e53c977d117a159407b83d907ba124c5498c4914521bcc278c8cb0cca199c7688a7c892729e4bbe88bd1166123410685650ebe14fc29185210926206c49284f10de6232c332866714fe456c50144f194f25df446188df117a123410683d11332232c34992310dde183c2f4870f23b213c4658808513e1206e53c977d119222f410683d907ba24a44cc88cb0dda13ec0a6881b019a033c4b149998cca199c4b1ca2722b627c2494ca792efa230447a962b01b1236e3328671142507661ec83dd0de21bcc55740f795a2158c4b188bd01ee4be456c88db133224a446586ed14f20f641ee81d8925324a45628ad1155214fc53c8a1724ae003250bc929158a1d2452a873f07222b824ccc3b50776021450b496395a22aa44948ac50a7e03dc97c8ad914f25df42b989630902469c5464929925247cc4cc492995522b447278ae107ba0f6c7298a550e820edc07b8ad911b64be42b18a7907b2498c45e88cb0dda0766b6189f881ef2b44554892914f20f441ed83dd0d0e07647298e4f14aa2b843e18a390ab226641049263030622f49ba95f310ca03dc9c24a3995a207647278ae11552152c2cf858d0dd60f741ed8a7907b214cc7f5914483b311845468ad1155229e401283db158a14fc0ec8a3915c21f0c39f88f3089a18a455c8907118a498cb2689990176258a55ccad10f861da251cd0f503b32b140ec80d915a22aa429f8a7924ad137e22d8f5c83b32b445548ac50a7e11845468a790b3e16343758ae10abe1cfc8a88963147254cc55c88c1117a124445788b30a42076426f515195c22b44554853f14f20f6c05d84510c523dd4883c3a100193dd63e19021257250027b9c3dd220e134c8a84a3987b20f746248a390e7e2b44554853f08c22a344b19533117a22cc7b9852103160e5452a4f7388c22a345689533117a0ee439f87c3029211845468ad10ac62aa453c83d907b60f7442c8f73097e12f488290fd08be232c37696c29ee72aa453c885908c22a34568856307b20f6c1ee8f5d2d861bb4465845f1ebe12ec7b94f5d87b23dbc25d8f5c9ee30f641ed83dd1ee23dd422d8f6ca6ab18c49c0532b8cb60312993c5f106ce5a7a545c47b090e2a2a98bca8708fa2b320efc8bd112a230445795a107c6077c232474387b20f743788742a62740ac7d082cd20f532c61068cb0a41348242438adca603) (q (ReplayFast.packedGroup 6 0x4742cf858d0dd629e41ec83dd1576144c1f18560826f047407b81370da22a441568ad4826f041c06980f707b60f7409b81d9149e44f449b8ad508c2394c3df8acd157e3dac2f585650e7e467a0ecc13703b20ab68ad80f714f2286c8d3846112ce2b742f58cca83b303dc3e4813722b604740838a7907b60f742a5845d1182230c47a88df055a469c23083cd1ca607646bf8ac2879b034c07b8a5313ea5d4c4a142ad94f203dc083811d0a96117445f88e90f92077e39f8766826f047408380d301ee29e41ed83dd1522291454387bf1ca6152c22e8a83117e1cfc4748766823b041c06980f707b60f7409b8a49155a394c3df8a970aca1cfc22d811d14fa456c2308a01154e199c156411d87b6041c1e690ff079a041c53c80f7155a0f741ed80d31492394c54b8a9f0a82117445e889511664c840ed84650e7e147c08e85650f7e04dc22d88cb0cda19a446088f512460f4423186cf0d96207c45281df07ad118e07b8aad0f7e04dc53c8718879b2a7c1e6898914f203dc0838aad07ba0f6c0698a491ca62a5c2a0845d0aca1efc45e873f026e116c4658671140202143368669117e23a4491859f0b1a1bac1e883d908be118c26a846b0b3603dc3df892307a21b3c365858510fe0f7cabb80332b8e35744a744d587b243c2235cda90d9e1b2c95743cd87ba0f6c0698a491ca62a5c2b280f7155a1efc53c8107153e150422e88bd0e7e04dc22d88cb117e203c459859f0b1a1bac0d0923f0abe0f3222dc3b5077622421e6c3dd07b6034c5248e53152e10a42a0892301ee0f441ec866d08be43dc8a186cf0d961614ae8887f2381041e06980f714f20f6c1ee8027020e04dc5248aad1ca61efc54b873f153e0f3453e845b1312157c22780a3289d0f368ad83cd0776280222dc3dd07b6394c54b854114f2120c4a780bb08a218a47ba838f0019041e2cf858d0dd6041c26a846b07f212f453c83d907ba116c2b0446b820e0f6426a859f0b1a1bac23544d5820e167c2c686eb14f20f641ee84bb09a60fe420885611eda05c4760446b87ba0fe489f445b88223dbc0b88ec8820f135428b855909aa11ac2cf858d0dd603dc1ec83dd0a461b445648ad5020e43cc22d8a91234e11844b3848d15b9041e36883d907b60f7425f84911576041c0a484df1521148e2cf858d0dd60f7488d83db07b248ec29a849121fa16542918461150e43ec20284890c0e3af4040894a8a47148c5458a868a470f641ed83dd234e041c4a98523156514d61ec83db07ba2a0c8d38461020e2afc4ab8523891a3fda28bc4d51faa0e5429a44d588d6167c2c686eb01ee0f641ed83dd09aa148c29a85170da22674b338547222a43dc248845b1576041c548451787ba449488d8517131e1544b3345358b3e163437580d301ee296452586d10a8a4492291c59f0b1a1bac06980f707b20f6c1ee8e531cae296452286d1247513562cf858d0dd6034c1ec83db07ba135491d855f1ca6291452791a708c2250c2468a5289ab034c07b83db07ba1b4452c8e530abd11ae2cf858d0dd6034c07b83db07ba135488091050da212dc25f8a5908d63d7c729931889ab0f641ed83dd09aa12ec1fc912c89ab167c2c686eb07b20f6c1fc912e88d70f6c1ee9103229612ec8a6445d8f9215ca1dbc3db07ba43fc25d914684631bcc1b2871c83c3034c1cb83ad13a106b637486a281b3521495c902081a7036406980f7035a264c4c486d124ca1efc3a081e12d6a1d9c0e8c1d122f5078606980f7035a264c4c48521010a25d400682a112e103660d681e11faa036454f8abf0a8a135206cc1e11faa06b407b8a7901b22a5c2a082311452148c88340d981ee06b42cf858d01b21bac1ed83dd0da2152c92e81c7089d078629e80f7035a1efc3a083b714f208c40f08137153e28a42b18523079a021453e846b1401078629e855903c203dc0d683d907ba135422e86ed2755117629080850ab214f429a845d140e19c43338a8308c22b0a29ac5630aed1176290808507b20f6c1ee845d020e236c6d589fc88bb062c290800d0a7a1d0423087dd0da21efc53c96b50ece083448388c510de15cc990845d2b2e252a290c741041e5ad226ac1ad01ee1b443a0859f0b1a036437583d9126e2afc2b2818b09aa14849908535159a1184543857708be43f425e859b82923dba2bbc7bf0e820edc46588ff2c2114d636887bf1199135636887bf0e823d921e6ca7922b6469c2308a01129e2a9cbbe8667255908c61ec83dd044331240f0ca790a2627e20d6c0d301b203dc1ec83dd155a26740d68c4915762b548f291f3159106b606c80d3133a47cc06c8ad501b22b242b28a3d01a626740d680f70e862ab41db87c90a7e088445e88c91196078443d808506ca45aa0f0c1e1143508863e48a79241215ca0d6c3db07ba1cf43a48d9d1591034e2cf858d01b21bac07b8a7907b60f740c180d3155a06b456a87c9041215dc45e88bf1192203c43d82210e7a1d24564853b03e208c400681a9026a21649b284d70a2508c607b80d901a62b541048a790f922ab40d68577117a232443d82210e7a0f6c1ee8749159214ec0f881e7117e203c1ec916b24fe0d9409a8a3d02f23124289422190ca1f242b1874303060edc46581e1143602148b5836506f60da451e829f0fd6271a0f0c6710cce2a442308adc835b153456a40d38342) (ReplayFast.packedGroup 6 0x27fa2bbc5770b1a27dc4b98a19076610a450285490d9a167c3148e688b3f15dc4e480ff044e08ac78940ff8b1a27dc50480ff101e21cca0b40ff81fe28244b980a30b3d03fe1d780fe835f12249c940ff8b1a27dc05d8939038e06bc05186cd143219b43e2975510f2200450493af13f603fc2f492a681ff15dc4e4858d13ee1f1449c975510ee237c43c8801045a089c1148a0f0c624fd42468f511f66406483380ff0d2209dc45b46cd8b1a27dc1078a088cdb2864502858d13ee028c3368d3b12e519b6502858d13ee02ec49c8a090a8219a624492f48b97150450441af814615dc2c689f70c52172c50c87c50cd225cc1d98207085206bc50246698b1a27dc2e58a190f8a163c2ce85770cba112405180bb12722824baa887910024ebc4fd8677106a17a606384892685172e2e583af12e5172e2c689f70ca2283c051930910f2204c504859faa72281421489f32bbe15344ff45778aee0eb450c45778b3e19541d589730b1a27dc1c989f3030628242a79681014654c440a85768b5718a4b40459f875a0eac4b98a190b3e08b4113833f072627cc0c181350b1a27dc10389ff0aa206a440a85771411167e2cf83ab12e5167e1d68a190d9216344fb859f140a16ac2cd459f8b1a27dc50783ad14321b243e7842913e61d042cf87670b57242443d95708b3f15444ff459b8a9236a22cac0a32d01163611682290b1a49a44f7458daa7a0e7c50a82192ae6283c3e3858d071627cc1d18a190e822724318876511fe21942c7859d0cba0e8483d838b13e608a44b9946f068640622c6c58d074628622c6d53d142a1b444ff45778a9e1f0c484822d044e55c443c88130aee04d419f86c91b521d9c502874113e610a60ce84288aef153c104927d2ba254d44f98a05030210a22b9c67d060d159628495988ac3024408540af801a085c2b0807528e602bc9dc4561801a042494c80dd015d021604294688abb00340408f568a6b175c14792488a4713949e4451f807a16d4a5a451da436345416a451781c20432278c7270e5a1eea270d3c909bf39b48ef44d5899e12f487544af8cf22d3a249c5b90b563ec2248d0a121563d1c47e8fa888cb1bf42f143c98f8a39fc1e444639d7211942318e9a88d700343aa87592c3511962318eb508023ada231c409083610548784461898e12cc88a445f89861304257911a88bb151c2a8854d1a8d116e1048207040a2cc2214c22d04561d6c1c443e7840e08144a243dd8a9e1da21edc00d03f20394074817d03aa05e21ecc48d271d0f363389110876f21dc1e342ad85ba0e120f0c6f909e100361e682ad07b20f6c56687cf1ed607844ad848b07ce00341ed81e112b63cec1e68acd09160ab41058a9f07ba372455988e308b6200455f80fd092201ac1db41e187b600341e68acd1ed60ab43e78a9f07ba3724559858d0b2a0784214869508b62afc24883b721620204302445b91ca21ec1e68acd055a4c248f9899288530f341ed8acd07b217942f78ebb010226e21edc3d92dfe0f6c8ad83cd001a29e44fc858d0b2a0f740b892130bca18143978081244a2a9c4a78ccb14010f6e15687d1079a29e400683dd1b920f6454596b11186237c1ed8ab714fe19941f3c6950bca5b3a1edc00d14f227e41ec83dd07b629f4b7f96cf02e2362a1edc3cd15160f641e8c3e321210f360068a7913f20f746e483d908c25bfcb6781710e5e489454f8a7d15260f8c23d909083bf083c0ef43b787b20f74750909307fe4212156c9810019088605182ea83c30f641ed847d090e5a3c54341df890e5b22012c667004907663e996c4826f033c24192b52c990476053810785423bba07bccd91385034e42f8824810b462c2bc402584920bd200bc70106bd003600b8085004a1944aaa89ad010a00941d183d907ba144c62480850ca2555400680f707b23aec0408c6506d2269a012d27507b20f742498daf0109005e00b8025010a0f6c2ae844c804b02140698025073a250a012c3db010a156c06983d9020e555401280a31d7601ac08e8a49149e292c529853f1b3504761ce8084820f19440424025810a0f6c2ae844e802f041c0428025002e0f6c08e80c50f12114208ec2c903c20212083c085004a005c1ed844d2656113a042c085020e2b52042c107023a034c1ed83dd010a15147c04085823a03dc36887bf020e04dc2b480d314f20f6c1ee8a4f227a24dc7298abf0e7e1d9c48288ff11ea4c04b168671141602141b28369146626e418b825924d1041e1ec83dd0442041a0a7c3172691041e53c80f7020e04740ec854b08ba230c46f88c111ea034c0a78a1f0de658b41b28085001a27d4a448a5323260e7c4e8414f94f203dc083811d03b2152c22e88c111ea053c37982ad2c59053e1ee83db1ca629e407b8107023a07642a5845d117e23a40a787c903be28ba0ecc14f01ee29e4083811d07ba0f6c0698a591ca62b2429f845d118223d48d283d9055a28f462481d8855b0d941c5800c829f03dc3e481370ad2047408380d314f20f641ed83dd0da21b4c3668a590e86394c564853f08ba230446288af076e10a40a78a3d07720ab425d851d21e2117c46742ad87ba0f6c0698a591ca604dc08e81070b3e1634375914f1ee6157c0a48f70829f0f741ed8a591ca62b2453c83d107b2312418b8abb092244c427090d707ce053c11241d9826e)))) (q (q (ReplayFast.packedGroup 6 0x4fba529c00d1b31075600681d491f3003447c4077801a01da527c00d1ae1292e0068db0815700340554a49801a5d8a522c00d275128f600695ca94730034b144a37801a5e1a51ac00d2f1528ce006935e945f0034bd34a29801a586a05bc00d016d289e006967a944b003496f4a1f801a4e5a50dc00d26f9286600696e6942f00348994a15801a594a509c00d2a9524560068914941f0034aab4a0b801a4562504c00d28e5281e0069474940b00349e94a03801a51da500c00d290127fe006945893fb00349bc49fb801a48ca4fcc00d286127de00693c293eb00349db49f3801a46ba4f8c00d251d27be006926a93bb00348eb484f801a213a4e8c00d23f127260069186938f00348c249b9801a4622014c00d0051168e00685a2935b17aca3f457d8ec215f24d3c50f13bd26761cd83b112f52666116822924d228824c9c39f1289263e37f8e730a220cec39a498b874627b24c4c985130f0eb437a8a3a930b1bd44e6498181fe0a8450e8985072a10a41c58977145a26045104985943a0e5c51d4225822e1abc1124981840e152469d82cf1cd125e6113822b1df1242e4858450917702ec42c8979042622ec0fc822d044e052419f872f02f125f63d686a492f309cc113858f0452165c303957e83ef07d40fb4939841224e248fc209123d1186261846092eb199c7bb49738de64c9a4b8c5931b9d259e10596ea92c7033c992495b8b7a563a4abd5a9126d0f3628183cc924b168449248e1807e23824a9c6c118d9253e6b38db8929703a46c0437f825a0dfa3c9c5ad2f6905760ae8792855b024c1564943804e37ca49fc0271bb524ee00682ed01fe4a3249cc7c326e924de30f91ce925f140c8fb4929aad644da493c7bf221d249638291ee92471f2cb11490b88ae1564221490985420e5452640f781ee3e347d0827b1d092396113822b11b75c547d448cd844e08ac259c4b3206122de1d089d2915b194478948a98b6218d2452cf8f1ffa09dc0418e929123062c9ec486d844e08ac7c7485f81c220d242cc227045255fa424c22d045205341ac4825909621240f2834d0f3d2086a0b881fa4020bd240dca3f030625fa40ac97f0a9e29aa0e8c7410f8a52140e89380900b20542a78804902b26342a08990900b152455e47ed8e7a1cfc3a095b68fd7505cbaa89588f6f21c48ff88790776033410589030f3b0d3c0f247698f8a5d54ab8892c8b9b0de42e6837a8ecb08b41148a5c8eb7081c9c0474992f6029c4a047478b1e165c30245cd855217322d5c0a30b551c6693489a48deb08b411492688b1b056cbbb44698592089c011822b002a24ba233c8df0ffe089c1148665247259a434a437581865a0207fc0ff0e920dd4ac286f50ed2120c3a3895c86eb1d2407f8375045a08a41159585291a483417f87b10cbe1e943d6895d018e07cc0f5940507120f3c113822b128a083c233893520623ea416696d088cf25144a0893d075a259423383ab1259119e3a0820f0772158c0c193870a9e22f48bb88650fda0d141bc437586ea03bc38c80ff045208aca46920d0f4a119c4d582270b1e008c2ce822b002a4aac1cf83a3018a268432e8f1288cf03fc1ba948d0f6250143d2846726ae2882233c0ff0e920dd42338469045608a417f81f9291a1eb43db87a5241a16341e182270b1e0a4c71395892ede465cbbb8a6288d35234115822905fe07aca1c4467a91a08ac11482ff03d61e942c683cf14b50dd63a4820d01de158c38c80ff0b1a08a411587d10eca119c37b94170eb6523417f87b10cbe031ca0283751449119e3b48747137a033c106858d044e08a4115948d05fe1ec432f87ad03e607e4a028a3508ce0d941498e2715ae5624bbb91971569119e3e883b522d645dcacd88790a7a13f444d846908ce0f8421384f90a722ad456086f902a620823b2c0ff0e921d9411682290456523490682ff0f5a59ac52847698b1a08a4115920d15111d963e8820d0b1a4bd4a0b875b148610a45408541072e2a3a3adc53d1aed1d2607f858d150a1d1c56586650ad208b4114822b2b0a523417f89590dea1ec43d287ad018e07cc0f59405071228c45268375079e29aa1bac3b9045a08a411587cf04164174818900f06e60d2e1ba8349069649e23a3c2290456483238cc0ff045208ac90687188e8b5214734859e8e87142caf3471d8f8a5d5238cc0ff0b1a561438c871d0dea25742418a888e3b163c2cb8273044e08a4302973a8e3303fcac282730b1a089c1148a851596256437a91f51f52403cb9d806b04f222b4a9e92c714d51bd607f858d0e321bd44ac471981fe1634246848515091c3e49a848d13bd1bde9a592f50deb12044a446ef8a9e4bd20c8c22d04560642369c6d3157a26442a38a9a8da71b4c4c6853f130d1b4e2a1854d15291b3655e8991030a0c3a336c93513ae27944e9896d13da1f3c10593472ae117a654a898713b2297c55580a71a75172e10586f68b3f255421489408b1b03ac341879c8aef089c2c782290b2e0a4c30244418882244a07fc0ff141214244ff40ff941203fc4b986cd0b1a27dc92b96c90a86121c244847b140a283c49c92f113f503fe1d780fe89673c241658fa881ff15dc07f84b3140a15640a48f14896728642e58a190b1a27dc3e286cd22f221cc474887910de15dc6d48a0924ae12cc1ca89f2896728640c592bf0966) (q (ReplayFast.packedGroup 6 0x3f407d802d25e6022421943a59306296c1d289d688cf08340668879118a2004bbe841f01f90ec607f8191069a0e66b659417071f21e443b880111be15e420f8974869b03fc0c8866712b203341cc834d14d62b4cbae948f0c5218c4051968113bd0d361cc834d032203fc5698991074a0e3c55389de87330d341cc83a913210e6607f8959019a06441a68667044e08ac1cc898314b60ec4bae948f0936275a1ccc95903220d341cc96dd12fd0e663af81912dba0e621b9c0ff074a0e3c5548934869b25640c88373069a277c07f8caf14990d361d6839f040a03fc066819106e60684333866d147e29dc52d881b0f820d3474a89aa869b15a43e08741040a03fc06686670776119c4cc8869103a1e7c1a6946e8cdb06442d5c0ff019a199cbae85ab291d0dce0c883730b2a19b41c6839b14ee5b74547466d83220dcc2ca866d13ae27b41c896dd13a519b60c883730b2a03fc06680a7291e0e5c1c58a768b2b068407f8227004608ac00a896507360e440628935128a10c499f4373885206442ca839306e516563af80ff0322199c066927107260684343838b0cd90dce3e080ff12aa24d439f85490c6248648c9419183220dcc2ca867107262932338c6710f6e0e7c1c98a3e8f6f4bd42a785430a9a291c214839b158d19c64bd899d08520e344cd897f100a4bd22cac0ff0b2a03341b981910f6e211c1068671130625fcb65941710f2200444d8ab701f919c610680ff0ce21fbc05393890ffe230c43b9387282e29dc51f87512b6d19c62a1867125ea274a423c0ff13be29344c880a7085208149c48abd0ffa061440786d303551ede2ca8373032203fc3db89df149a26440538429072208149c48abd15a61ff40c28805104b203cbca47b78046064400a80c50b2a0dcc113822b041a1edc4b6897b08520e444c6899b086251023dbc20d01fe1edc3f780a727121ffc4619387104a0e8c52b482588520e4456347ef939e10a44ed47b78ce20e2c4e74671841a03fc053895f271116561b98191125a25644a0842912aa150c1c592f512890dce0c887ef06e624b44ac8825128a224c97a43738fde0e7c1b987ef0592064454486710f6e19542ca47b7843a25fc490938b14ed19c61d687ee8b2b03fc3e8859526890dce3f78373075a2b4a1b9c7ef150a06444c8839f14d6060c07f86710ad21da41b987c510e21edca484825878a264a3f7c0230322005406280ff108e213441287ef13be264415096e528a91fbe07f821d0fde0a844b6891d27151fbe07f937b0fde212a423c19101fe24b44a48959126a08240c182a126f6212c42388c510ce4ddc3c68497112715344a6484d832203fc4268a8513be26441508205014e4dec9b19388909b03fc066802303220054062884d1126260c52d89d70fa22a5a449c0ff11262ae44e9489381fe0a847e9937b014e47fc97f897e909b03fc1d1882513362acc4f6482581fe08ac4c1811d13ad06461d081908fdf03fc3e1820d118a200444d964d156e48e20c8ca8901fe06444a48959128a505c97a887911364e64213839d12ca156e2a5894c873b03fc1ce83b10ab6250449a942312a9064607f819107321fbc5698a85073a0ec452689df0542587c9bd8427108e156c433942715791fbe07f822704561f449a280a30fde2a3c1d888ad13ad1fbe55c80fe873303fc52d8a77073a0ec451f89d30542587c9bd8427108e156c433942714cd064607f822d045206441b9820d0f860e6452d8a21197e24bc531439981fe505c97a887910e2152c2a08801113647fc2bc8a7b00d603fc113822927324d749bd92cb298e224c3f791f500a90dce07f822d045229ac5428a310f8a32fcbaa8ab110f2226c89c419181fe0eec1b98a6b150a1f142b48671268a5d5443c887110e6200444d91ff11d215e49cc937b2f1e01ac4db8825149a0e640c8842913be1cf455e82cf1196500428d87b6904b089c11494910de64524567437381fe0dccb65941725ea21e42a58801113615e455b8a7a86e7083407f8a5b06e628fc1cc842913a6299ca359441117a230c8ff87ff26f60b3c9d7437381fe19c43f687c3041a158c06683bb045a08a4115884d14e62abc4d5824b2f1e3ff480383731049213607f86710fda1f0c2b183bb0de6243c1d5884d2dc2274a557c7c3041a17fc557849714bf152c52f4aaf844e08a446187ff2bee48e2378c0ff077608b41148cbf0eca298c53985050de24ab46da4a89955e265454483a114dd2a265658a89156a2b6c97a854b15452ad607f83a9073a0ec45378a5113ca505c1509292955f03fc4ae8acb15122abc56d8ab514de2ae6b65941710f2200444d8579156f10249ae4ab581fe0e9c1c889e514a22ace05390ec955f50442a780a725ea27941cf8a6e955b03fc066897f14ee299c10280a7030a152407d92c52f292aae14b89a095534b6c4a04aa7a5b62932109c1f503da5dea0c9c5590326084a54fc5bb0cb92a6e032913a952f029c9a14a9593ee073a549ca45039d2a4604f86250585084e10992b0951b03a40144a8ba48211d47464009891a083495b40018002002409e4a878b2e163c3034a838bf211ac527819e95031ec43d2873294ff168c4888600888313fcb65442f8bb25dc20f0c44103c10036006842e94fb003470b4a79801a38f2371c00d0dc529660068e4a8e4300343904a55801a) (ReplayFast.packedGroup 6 0x14c00481e3032219dc32a948723620dd4b4087bd014604dc4bf8a7314d620541c9850f09125a6c51f4137826e03fc0668227045245e443c880101ea01ac149419183c600241d58393032229bc4ca8a5104161f148bc81830e8221e443988c5102623a4565854f204254d43b384cb1545064600481e307260eac0c8897b147e5eb452641918012078c3e080ff0cce0eac09b8191109621ac43c921b12064c1c535848d069506461d5813701fe199c06688c506e64c1c0c8881e86e729ac40a920e83230eac09b87410f8203fc33380cd07764c1c43d83731322060c0c8802703ca0e644248a3086e721dc46f87c10cce123420341e3873e00261d483730742522407f8391071600243e0839d13c9002607f800903c60e764ca8a511596029ca2a93db2bbd078e07f86670c6248440f18a4c801303fc06685a1044e163c2ce82290b2e27944f08667246259a400441a9835248b409a84328723008c00a80c50ebe014c2c7859d0a7a201421b8453291219721b9c75f00a60dcc1c883b3085220121c8c3950a7a16842c7859d0b2e0e4410587c522f221e41ce83b113c10e76105917910e2219407f842b073a4d1405188cc873b0e742448abc8857082c07f80cd086e113c051844d268a18a4244941514990e4652f8a6a86e70dcc02980ff045610ac1c884290ab24f949b9873d08ce274c5358a3f05421224825446780a6082c9c08629236110ce364833e872303fc21989d307221fb45358a67072a1f0c51f818b26ee21ac4628489092d10ce2198669157910ce10587c522f221c44328e69072a0e7407f822704564d1497a80a31dc6277a1cec0ff073a1224a138a4c885710ac4bf8669132110ae3af83b3085210ac2198a6b09122ab2219c0a7085203fc06687c5152e1224366442b8b42163c2ce859713a619a44f0437387521d7c113858f0b3a08ac32e83731e2611a447280a3038e07340d080ff019a08b4113822b085629bc56583950416294415094151e7e3e3c81490370c66045c2a591b6885703fc318848d121214721b9c9e506e6274a203c4670d290dce105930710ee237c1138229052a17941b943d9814e503a1a5c56301fe03341dd83ab073e0e4c4bf87ed147e206c378946f069628821d8c8c528c614244ec43a98752268407f822d045208ac37a89a5076225a41ca89a905423ff4814834320550ec637a89a507b227141d489a1126203fc1168023045208ac00a81a1014e03141d8838b13520a847788eeb06863bca1ecc3a9134224c407f8023045600541cb83af1352031408e896887ab1fa44159706876306843af89ab076634ec21489b4875324c41d48489136d0ea61d58969075a27141cf89ab2ae221e44629387136d0e9e07f8931049624f21d2c7d51b7d0e7624489de87331e744874391841a29aa1c7c74f2b750dce3e0947d01fd0d3e37f8734869b08b41148718852f1974234427f840a029c99a4191959625642d58a6a826f0834102899081f70e3c07f40ad841a03ea045c7cd0d290226066800880a70224029847f0112014c2448a848113014c4a4847b12b1014e07f8191069a09fc044839900a5022610680cd0f9a199c44e8895100622f446c80fd2efa107c34a40538322022413f8297069a083407f87cd0ac6199c979954501160e7402992d326e2146428d839080a703fc06680530012102ca9d405381fe02b410685430a32146c02993af06e61ffc46195da80a70f5410680ff019a1f342b1866707760d3c66595db026e169c45e91f1005a014c8ff8865119620ec2e682f4869f0f843e6856301fe199c1dd822d045213f42038695233e238c46c86ed09b653548ff814d069e0bd2056c42b041a03343e6866724363f4c42591ff118a200446c8dbb01fa524c34a802d0b4e02b21cec34d04fe08340c887cd0ac603fc113822b19624e5424b85190a360dcc0518ee3072313f41f080ff0cce0eec1168229108a1a4c30588e30dda136ca6a814d069f0d3c1b084f914550dce07f80cd0f9a4e9c9d7408b84fe064404482972a8a4bcc1a680ff0f9a199c045884b11c6486ca4986950b4e0dcc2038cb086e718f48c794c6852f03fc5478a5b074e0ea41c889d7130632bc521408b841a03fc066880101f6022c5478a5b074e0ea44eb80a71305022e10680cd100203f4462808b2ef909fe044896504fe0e8c4a2427f811225944a4834d01fe064433386f7282e083cb68887910e221dc44d91ff11be4e649bd8975084e169c1ce892d0b2a150c4a094c70542466c8ca408983220d34044827f0ab61bda13fc0ff128a0dcc49693871186237c8c98993126902261a6820d03221f3407f83b101120f6406686670d26238c40080fd1136028c969854f26e21d7c34382270b1e1674115827f0cba3c4c07f8ab7074909fe10687cd01fe022406686670d26238c40080fd11364b4c2a7937105920e94045c4092a89022604486310c5203fc2a7940d01460334004806b0cce48c42f2820d0f9a4e1c8f8822704525a0455540898c6203fc33380cd0f9a0e94044931101fe0334333820d0112212c17a921b0c5618bc31887cd0ac6089c11485e50866227440180fd01f601ac13f805101160a5c48d4433aa8a102caa2820d0f9a101c09b408b90d603fc1dd821d005a09fc41d94b10e821fcc467808b0b9902263158631041a2314400889b28d6))) (q (ReplayFast.packedGroup 6 0x28c40a92eb266a2034408880f004e219445987ff10324e14a3780f502360a9c027806d0fc6223c37a94d914424c8c1258a67086e403207dc0d52d0218a41cf82d50fda034432a8a6f26de29aa06ac00904e6163c2cb80d52d02290442c40d5830603441cf83ab030e03fc028805301460ba406a80fb15b61a848d885e50f7a1f64569830f268a2b7c2b896a1130d0356051800901fe0344066876910f2200403880f481a301444b280d113260e4c1d587c50ed22504496887910e6081c40988e903c618a4b4080a304a24baa068c0d100a2259407f8227004608ac00a89350542250421483950716255449680c5128a1cfc2a484310eb503460048273045208ac06a4051875a014400480ff045208ac1cb83af12da25ec1508ffd04961bd44bb40518012089c0118229002a06841d683a3072e03141f380510306206c4a089cf0e920344a098eed0ffe09d41db4051801209cc07f822904560eb41cb8051126a250415080d59ffa1bd41d340518ebe0eb41d1839700a2200401181a1002a031400480ff044e08a411580cd01a2047406a814d020e3e320a6c3ad0ebe02a443891ff01fe0334114814d05e2240c1548667263627943289018829b03fc083c24b1309035676d93371dd9034607f80cd0046068400a80c50012089c11489cf0e92504c48b82771dd9014601181a1002a031400480ff044e08a443c8051019a02a4a0980a706ea3bb451f8275078d02a60d483c706c62622028c87910d603fc49a894501a22502004c0ff001201444b283a3072e0ebc1d68945128224b449a8207030602a4435887901a34b8c9bb40a980a200244b283971282204c06880a906161bd449e40d180a200244b283ad126a03fc1cb8941054208b4115902881530874028800912ca0eb449a83af125a08ac113822d1232008c00a80c50746251410380ff072e25041508183020e0354068814d01521fa442a88330fc2208c1148189052e535c11b857f06260b4c78b834320090b4e028800912ca0eb449a80ff072e2504150822b0f0a40f214bc051001225941d6893501fe0e5c4a082a110d906261138229045618a41688f8b12f20d0ca828256829b3b6477881a5026a00ec08b97590fc23bfc4119706820f01440048965075e24b41cb894103060e8c1d6893506ea03fc1508945040e0eec11682290456041c49e814d1ffe37541a3414d81fe0eec114822b029a0d140f2414d845208ac6e583431bad041e028800912ca0ebc49683971282060c1d183ad126a0dd44a2820701fe0eec1168229197e0d644a8814d0ace0792028c34b001203fc06680530046005402883a3072e0ebc0628189020e25b44bd82a1052e5d5443891ff10ca0bcca138795131a4ddc0c0931c852f0ebc3e8899083570a84066884b10f20b4a083c3a900120d2c02883a3072e0ebc0118015018a06240c380ff019a16842c7859d0b2e041c4e781830356212c43588792eaa0f1c3c687910f960de417a89eb06861d944e641ab87460ebc0c38053100206ac4f287cf261221dc46f870f01fe199c066822704521a54b3480fc835723142d0858f0b3a165c33b89e10fa2382c2ff89e9134e518a083c3a900120d2c02883a3072e0ebc0118015018a06240838297035621e214bd417149906ae07f80cd1002245c0359650820f029c1a58051075e008c00a80c501fe08ac0834189830e03fc06683bb045a08a411581a9103625fc51f80a705420dd46c38ef11dd607941a4814d06b228820c3c20b040a25fa028c00900a2082c1028a770742266a028c34b001227b41d4858f0b3a014452b8429072a0e2c14b8ac7133606144f680a714ee03fc0668189122e01ac0d588791026061a0d5c22704525d543e5914915bd0626563899b030a27b405387fd101e061e0d585470bd101461a5800913da03fc066805305420dcc0c181890316061c4cd8ac7074229dc02887fb0ffe47fc43b82d385e61e44baa4051874229dc07f82a11256033410e8ad3282e21c443991ff10820bc41bb941501ea0b4c018805107a90dde0518225886e08921b9c0ff054203341158375127e03fc1dd822d045207940a6837306b228ea1b9c22904560dcc1a2c345069240021bac0ff0542212c43582f30f2a4dda1b9c0ff077608b4114822b06ee3ffc435834783ca0d1c81f434b801203fc06683a900a60eec11683ab07260eb416a8a571336082c0c180fb15b619dc4a1952d15be1f2cbaa887903ca261c1a5836520b10d2e11483450692402207dd30915a6123407d96ca85ab0e7c1d68a768353262c4e9419189124e2a09bc3ab116d00261d4822d044e002409b895d0322264c1d58393125a1da44a0820710f221cc3a08183102623a40d482518a9e25620f1c74107ba25620c8c13712ba1d7c07f858f0b3a08ac49a865d0c6211a481d83950542250209bd489128a014c3af8137126a064405181e312aa10a421b83b3044b156422741e38f8a1fac43988e910f2204c4ac820f123203fc1168227045208ac39f94230a8225043a292050ece0e5431682d1059e1bd44968f8b1f2224f4ae88251044906464ac8137126a52244a2805301fe1f0c90a820f10f221cc462884111d206444b087d90bfe492c31482d50e8a0a842a0859e8323083c3a1894c826f264c1d583930caa1da449689412d0221e40c189590146204c95440098752) (q (ReplayFast.packedGroup 6 0x18123cbc01b003a00642f98a828f2311f45d647498e921e4478f82cb20911e4616682d11ded1e3631084428ee3361430385d323bd07460e884892d391da61a191bc88d70efc235830e8eb70e3c0cf47499dc23f841678f968e8b3e6c77282cf1fe51d0e085956d0266280a39fc2172c8e05e238cd0cd022e3d62387c199032a00a237bc6772cb91bc657d847f09123062376d6cf2e825c22366c66711b91afe1088075140e080406d810113fa073a35ed1b10d2b11246e846938912566a344c1eb26c119c61e081590401108e3e4820d00e2108a336c145029624ea31ec21701be080231dc63b090e11f457f8dc7183118ee6188b0108f6371c60d463794961c8a319c3ef12e2538a2b4d2550c361142283c5bb2b69054e2b483b90a0e054c40b93528c5f1544185406380c6017c100404f8d5a013a316c3870401171602285c48c27176c78d92408c1706c410045e98dfe144439a45cd8b9a5dd47be84cd1ec117367bc8f868b57471ca6845a98cee20d423a960a8b4f026c10045a18caa4ba22cfcf111e0a105c1fe8e7d2e823c1a2cdc5b30465061e0c38a9a885f061c2174595830e2a522b8c18714fd13c60c384f08adf061c728456d830e39622b5c1871e5d159e0c387708ab7061c53e4547830e18ea28ec18719d110d60c384348a37061c3cb4519830e5b8a26dc1872231126e0c3976e88d3061cb3b4467830e1af2229c1872f2d10ce0c3916c8857061c96c441f830e5e9220ec187238510260c39562880f061c35f412b830e04aa202c18713ed01660c3805885fb061c17e4403830e47421f3c18712210f5e0c3924687ab061c8e543b7830e213a1d8c18723650e760c391be8697061c8f34345830e4712090c18702410c3e0c387ba8403061c100430b8f7e583a169c2111a3205e210ec18715360fca0c3cde92a3608746fa8de9030e15bcac483f9081a05c4726421d9bd208746fa81870ade357cac483f91b4908766f4803d1bea061c2b6856b0ade0fe4207840d17723934701821d1caa134c8e094c3110e384c4058e7129d2392213bc4d32989094602d828f265107f62c9858b0c0907be2818d24830f061c2b681ef0616144c397951b1add07be0fe81ef02fa061c6c1834b0ada35bc9278e771af20edc28986ad0e1a09420c3c2d304ee0f541a5828100621e9c2b687b30a261c34399924f0d1239dc1ce85b7046e20a446b81870dae0d141ff9522830f061c35683ff1c910b4e1eb82d284ef0f5c169821d1c0609dc1878e2e86970ec46b183e71c061a241a58dc087cf0ec46b184171b790d161a28e2a861f10746b7430b861e0b4e18582d31c050c2e344830b1c990c3e1eb830f1c0610646ba430f8d120c3c6b943dd8b16180a1ebc41f0812106c70186891c890f566b583d50d12387c1ff8e1887ab380c20b8e18878f1c34a7b43bb8d5e0d0cabd91ab0b510ede6c18d79097635ba1d8c1ef03fa35240ba43a98c861a8a1a4c5c106910e9e43f9576873b360c72083ff1ca90e6601882810c250e46166863c86ef0d0c08f43758bae1812187c409061d0dcea78844286970ffc6de4345868a38bc1ff8d7485a7397420e840305a635f21a4c61b0f0a0b7c32e4347806e52821a2c3f9080a35ba185c30b1afa0c3e2008d74861710242028e5c85e716dc44642d58bd617bc5b842d3a9ea3932154c63714c10a5e1b48cd2815302a46884277882e380a128c5b5252e574a120c5071a410876397926e83c7152c29f8c7483a3347423f8b5a83572d142a58b54835300640414189841e5b420c3c6ad0d5e38cca218e1082bb1bf437d87b1016e521a0a6c7d5277904de3d887a50cfe19ec08ec06d0e69041eaf18259274208fc120815d13f6295207dc6f92bf10356321864d0b4503463238657146902a624184851a5901b637386df0b45014ea9685ff2c4227ba028cca119ea30743458ccc809f046425e83d6804f16d426687610fce23ea004c00901fe08a4013804f073e0e4c028404f804e00240688227004608a41158015009e02a4029838b074225ec062874900da504a054c00904e600741138229045600544524053809e002407f82270452014c1658f8d04961bd44c04053809e009c0048227004608a4115801500a60e540628edb00db3bb413a92fa80a703fc1148051947e1bd43458a1c809f009c068805100a61164116822b13da273c3f78395071625b40c389d31a7615240c287c50ed20294721887910e621bc4749323257e166c48684bf1c1a40a2013c22b01fe0024068804f0046009c00a81a1018a04740288371076608a4036824b2a7a40241b389e880db08ac07f80d1009e008c01380150342031408e8984809f009c00480ff044e08a4115804f00da0a847fe8f8f04ea40aa036c13712d9013e00480d1004e01b407f80cd0416013c05180f50ffe200443b81ab0e3a02a2036c0ff044e08ac03580d5049609dc03640d5844e08a44e18f8c809f009c00480ff045208ac0278ffd05421a2c4c2404f804e002407f82270456092c027806d9f1e0a844c2404f801203fc12580d10416009c0288275078e21c44328371078a0ecc07f822704561bd40a4898514760a84218942703a228b429e8f14804f00241cf83ab004e25fc07f82290dea1a2c4bb402781a20e7c1d58187001203fc066805308b20eec10e82290306035416a892101f6) (ReplayFast.packedGroup 6 0x2b1e49b82c900fa58f40208a870faa01d42ce486780fa5e8c164893701264634aa0867901be4a0c2eb92990082219a562c9c7005204840bc4ac387f21c7a15fc22b0be60afc1f786ff08d5276e4ed8401081a3f22560cfd91f952afe311830e926f0b2408496472ab63c4c55f87d92f221a8c10b8936957f0b24084955b1e26205cb23956d00fa18f4bd1960b2b0d2af63ec872111621a7c3998abb8ce601b255ccee7059e3e7255bcd891c0a0b446dc462d8782059431691c6956b2ff460a836518752ace78b8ab3059e3e4a559cedd059a3bca558c4171d512abe195835c955b5bbc8464aab9ba638141668db89553085c4fa8fd09493026c16282c3032a19e452449d7af420b0215fc2c1057e1644aca499b9d0a10447d14999a9a25bfa4c8ce8d2dfd25967428fa507fe3e8a3b9c2c927062592320c6410c9627444c843898bfe389c4eb8a8080fb0204871807d25ee0b244cd90e300fa4bdc2fd877329120204871807d059206b49df92992c7a037405c80bb071208b42ce4389ac7a06b41c48998933702ec4cd4aa7acaa5bfa54dd6552d9d2a568269086951f41ac8388a8987f241b2542c7d50dd21a924c4d013217a0eec83049659ba650a46c44383a05a3c14167908c80fb26241c1941d250601f433c81c3059226241c1941d250601f412d825d05c24e0c11585fb12ca245e9e496fe80fb507412e80df0126186c164807d051e040c48b8a83a9925b3a4c4c38305922622539c03d1e55106620c908a9313020410b934d2b3a037c4ec455d86ba29cc3d187b123010e0e1c192832b720a3c350438399e20b2487186a1012608ac1c18337009215721c1d4af072a0e5c1c194b7042e02044c487a32c6e1a8a0d6c7d5035929fe46c91a894fb186441a4a7b880e28a253bc16303f220d2539c92106b929be490934894d7101c229833e94cf102493b4a63acda0eca52fc651076524b6203892c94b7026cad34a57858a5e7c2eb97a094a31274a324a4d83d607e40bc49899312285650a8292948f026c1624a438b460c9c5014a418b76270a1dbc5f308d60edc1d9479fa31a16243cf4a3f8b7e480a51dc7c90f7e353a518c5b50b7250cc7fd494587121d544a24a2d898a3e1a50ac5d7086527d60a58a148ee7085c0409649021a11a494c96510d120cdc023864313e9126e2dd978d2e4e1dfc3b9849a94571bfc34b4a2185f20a4a50ecbcd0a9e15045df49f78f621e9439a49ed8e16285a4f5c7550eb223e24f4ce31238d27862ea940292c30efc187834b869625824b2c96513c20e724f2c62714952786525870b04e20aec97b49df8eaa0e224edcfcf07f23f6a487c90f0a39276642189112706036c10049d78dce014a4e7c2a119c506660cc83b2938715b432e49a98082025403b89b9025613da494c9291fce57a47ef419986560e240cc8195143125c632b86471241167605880bb00520ecc0ca89708b1f16742c7865c934f471c9e449a588ce490a4cec43b1069266e3508109277e5074328897d133259841c4499999e20eca4bec7a112f9064e0c9875c932b061c1fa478180c609a23bac7750f01264ea7081eb2c161644219499192420c3a4c6c05f04dd223600c888c9317061c1f8498987660df49a449878e0207624c2c7d3083d260e2729684930319e417680ff07861f6451a830e92ff133c269905492f7133c2698ff49237246c8b44979899e17324bbc5cd09a649724b8c31d0711259630b89618eaa168a446c00f1119257e6b687070b4525764e3948282a72bac5968b4b164e2d1459b8b43040e06140a949598a8a340a4aacb2d16960d9459349518a7e152c68341ab835614fc2a08b4c929b1b8c5404949a9ba189a4a2c7590b45250659b8481168d24fe527964e927b12f42698f22926b04ac92147818f020c3a31fc1cd0c7d24c671d8450925b119c099492b89a6134488e44c58992132c262912492431c2438285a28a7302ac29c46218c420c3a48ec06d067d246e26984d1224524666fc8300922f0bb407f83c3058a26e448749118706026ca8f490f87060802486c58b2a1a113c1cb923692131dcc3bf830e91cb0c1446cc1eb03f219b40ba41ed8cfa0e54162410d83da07fc08648cf95221142466c7a90f721a7a0e1c44910be070a45bca350e6522b60b4816f0401229604880c4913b2a04a4348938b865432447c2491b9a101c1ab856d0b45223600d8a4890ef3b1c23d8b2a90db1eac3d0873283873a3475d41b9838606e4100486984224662433c0df0206492452481950ce1215651a83b68437086c085484f80da2a02426c17302d60802425ca45040121260928028908f2f9c604892f18192116b2585bf2bfd0036326864314520032420c0572bd520ee527878c906711a4014481f938e474a3fecb0b16120d9458a47fb8ffa1fea40ed6fb2151206e055853690334fdc638481783da07fc08548158bea0352408d0b70802425a406c7a30f621a8a401c159100520169ef833e9007005c1af85d30c011ff6b2b847f18c11fee5868b108fe740bc84d47ef9f5e40dc16690c08fdb16446cf47eba5f6210c3f147e98b6e36da3f3cbdf17a62f645ee83cd17a11f8ea25907a8fc3234c2be47c1a3ba15f23ddc22d067d1ede3da87a90e691ece04e809908391e9e1d485a28f3f0b0c3ce97a2875319cc1d4479d90860b0cb3a85910e36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a403d8075042e049497b80df0c7a026c562412584e6019410b807500f6525c1db815902f208a499885870b2229bc0928a03005219c4234956c876f09cc032821700ea1a2c34a8cf1001a09bc45d83b70bbe05ac40c90748d2b09cc0328781292e01ec03a87d9028217cc128979b1b464bdc31e841f0c462922345c68b1d190ede139949700f601d413782690b224bdc524863c80cb0edc72f806508010ede34a806593620edc0328cf12ab6003436988bb136a2b6a369c16b04e626c43b8835f0b76203234ac9b12ab627144d88075076e019491e82732f462a1c0068c7110321e8c8c08a4a80cb33c41398a87250601ec03a8217001a55bc9828695011a13ac2ea817109ca0194353922511763e548044695950e03846e8956f260a023496487a30f5226a2345d3050d2a1a821dbc00d0fb23614a9e83b70f7219cc33a86771cbe1e742fc955b08022b6c34587a702e2556ca9e807b00ea24dc36980db12b9100656e840115291e765408acb2afd1a2e07f89cd0d16274a361cc4d18ae1a2c62043b78282556c3ec86a3076e1ed43d78dcd1b7209d46f143b78fb2085c997814107521b0c05d955b0bf254f43ec800d15b655a452983b68d8705042fc9283042e09cc08580db0f3a1f641d485f3042e042c06d93052ada591c40b86a32ab617e4a9e807b148605c439787bb0d85290e10b81790292290a52bc06304d928de2ed96fe93cb421ca8c8fac938b299483a47a7aad21e9a4dad589151241aa4d9c7d9045233b497b86792f2238d4952918115f6295a4d8c2730d4255fc2e1964a885310a4284850d18f125a63d589e48957052c0a28028825704ac255481989fa206246ac671013a282245dcc4b18ba0d8c62942bf877e0afa433c4470c4d215e42b88d490b32914433484f946e1bf40ec470f8ce619d442746bd849209ac2cecdcd07ad10a6635850f18cd01f62a28c72801b0b2403e884500190afe387884c8143519c5b5405183e202844e4400d80a21f64acb800c804721644d8401dac8e1d0a006c0510d7a0afc314807d059219440068229003a0a144db89c51356083ca1683b312d210a42a78e691369007615f86510fb2085c4c7801d0046165c115801505925324ab788bb076610a4bb982bf0ca20b242af859d089d22ee03e88bb15ae26dc4d589b3144b140cb65400d80a21af415f86430fb2193445b86df0019283e0a783b293b315342a58b728b3b25f42ce419383260eca488c4530dd5014602886bd2e11136e26d94030b45204601e8ed28e0f1c1c2f14103a48614ea028c6bd057e01f4164865100a201040818101016201d44ec8229292e271c408820112220c0a4ecc075057e11246e8804112fa19441649283283a52242ceca9b0b391e0633c925a8ddb2894014812b141d0146b2382bf042e55b43b9863d00f601d435e8dfd00fa1bb40288aa70f011bb610b93050dda4dfa028c6bd1bfa477c1649647057e085cab687730c7a276425993050d7a01f4abf92fb2e6211ec0288bf506ca3022568cfb5059640f2553c229057e1944164835d13fe0c5c06d8d570765299e33b86ec902301eca4489370ce11b4e03d9489126e213235ec2bf059216ec34d869914ce1b4c08480bb0ca2190c35e8ae1154e2bea369ca670be60afc34c869b0b760b2456c8ad1089202ec22586430d7a5604570930d15f608b4408833f0e5e1b4c8529089081a42da408c1710da620448524afb946a11aa570d59707652b7e7d1900b04ea41aa56ed09121060fec8514adb9f52403c13a907095b30afc34d9597057e190c56888172c8e55b453385f30d321a6c2dd82c9042e561c03a807b0c7a4c1406d960b0966290c56b89fd0d852b5e03e88bb135f26dc23d89ae8d87190c51a80d514120c3c36186c10265290e06d83b3148610a47234a67a912299c15f82c915a201f456b8ad38d321a6c5694ad7842e01040808a87126e02ec05883b3138e0efc1004ad39cde5bfa533d48915a20afc40b9647021201f45698a670c2e358454386bf0ab20e543ae4a67857e01f434d881714cd2b4e15f807d02122b4434d88170b760b241d98a670eaa0e04ac3807b150e280c0a28ad295ab3c147d182cb20591006206840120fd2b4e375833e95a3194415fc2bf0d412b3e28896849237133c48d4a3396e22d941b28b6887ef14fc5e14065a4c20d7c5198065012a37441fb4acb844e01b2564c2cd05a23bf249bc075140e219e38783b28f3f161c2c986ea8e37110c2968456857f01f41648937147e219cbc882bf15921c6c33b96372e823ecc46d95e108225bba017c02f1a850afe3cf8ad1159e0afc38d971b1d521044846471b8e36219a15fc2c910ce5e445688dd1057e5624567879f00fa24dc51f8acb1d510afe91e80190fb259d415f4ad18f3e2b3c84d83f921192b3e854879f90ce5e4449b807d15922b3c3ec91b10f3d2b3e433979115a224dc04a8ace95a32b244339791126e01f46e88ad10f3f48f400c9589059a0b243cf8e93082240b2568c867247a0064bc88937159f01f41648a3f0f3e236a564c8670fb20b2403e8937147e1a8cbc896370fe62b2446d4ac78c7a4a8a433c07d059224dc51f8867158e236c566d5e1159710445564ac799e2219c164807d126e28fc555963d15962b1c2044acb90ce0b2403e8937147e236c56391b12b025b62564c3f91559) (ReplayFast.packedGroup 6 0x12345a041e1998e340c68081e119c115ce254847a8a771644924857289a3487c21741c5838a06ec10040ab815614ea0e0c76f081106de0e081b70401120e5af8d4f0906347a094c129116111ee23d85cd09a22572532ca6517512fde2e0856d0ed619725facf43096a3d225f8cf112e52431a5e8c37d1e252f363e987329737196c175839b29b52956ad78b9b14a9106620c929c979741d483584c91e81188630e862097872ed4575848d17652efe612848718450d8624f8e0e864b0c941b04ad785922b5a292c525094d2a1e543803d00723b525d7c9fb169d10665d7841921052ebe2068bad8826429a570cae1161d136e98584da806f00fc01b4a658be229946874ba994ca30425cdd5af1d7e133c8b34b738fa622da59bcf552855147e59b908b218e3d3c28f906496e3365c6ef8b6989a6530a4d6c2b513592d9631184f096ab4b3491b8fc696971c044d84a85807e2a122b4c5910b1215a25a2c70926612cde13e900720163cdc28f901a961b16442c48604961301b44fb4afba0d6103483848118072204201bc03700763b5a570cc67091a31a256ec93108ad2b6627296ce8da71b4c1754ad795223c4a1eec59307b92b2e25a915c8f232ebc3c88bc4958f0174b674ac19e6e402c25e9010954f41ac7a084bd20e5130eb7a84c3210e133485b44c3898e130c8444a9b8b16197216ac2d5179617c45b74a9596de30e4618893918092a265098476950f3c1401a8f42950b00e476d4a7b8a5e149c2274a79a8162812532c5ef0bd6304a52ad12909a24482524d07520d6104c83c4303a92e016ca4a80df060526b613285a28dd31ba448446338b2618ca235c7d908d500be25f802e87b707ac1ed499393fe29e2495c4cb125518fe16e863e902b0bdc4c946cd89161b32211c48908450f5e1eb8814872316cc1c842318f9608c228fc4d30a3d1f1e3e389ac9487523452a44e388fa138a50dc70b143528064ff8a0093bb27fc4ee40d981b237823a1c7431bc10b6616c966294771f1c51d4893841248a231ec2db11250f0e1e1863c945b0564b5340d581aa0f5e1eb800893ff5614004459d849216724f8c4bf1a85274e3d88d7a93a31f1c96a49cd808a399a4e4c7c71a7d26d609797b093675c5cb5449b1ac7227fa4d4cfa3211a0b4478249799e563d441688ed492bf13044af44c592f2131470a483d8d5e20f24bcd11d223e13447b14977a01609d47d14297852e330c1b38cfc92bf131c51645698b3215a248fd2b313c9021624480848e371c6c22843b7984630a448f8b6a86ff0aa488441c386fe0cfa0d4c011035104965608fe480cb0d74b1c89c8801b003405e800d269e070c09280652c8e257c40683610782175cab683b692bf0194116800d063202ba4aec4b912f2446a49bc915253120ce3ec822d0d3229ea092c00d0caa003405e80650d4220cc092465388ce13da0d6cc272e66302a032c00d00ca194c0d648cd856e0baa458c12d0401019603280bd001903666e6827b1ac9019603280d8913b37941fd8e1a823b17cc3ec8a5302391d0e6e682751b71168660f8c1717ee0f345f54241848234ba032c065038622741958337001a0114aa996812c8e168410b89310e85227600681c305d6019429a92830da521163ec87328f772ea41b38b9a8f4f05140bc46ed97fe2fc41b28c068da70e4ca6d84508d173b3400c96708a431ee43764517937213da23dd25d12ee49ec2e641ef8a12143c0f743d7801a02f4b5941c38caa003206cd67d001901969a7800d8f3a019400680d917ca11ec37487d51342145c54291810bae1dc206cc00d00ca2f7c006806519e22f5c23d868b17c605644d080d92f46157418b8bd50a422f6a06cc065001a33c45eb87c508f61a2c5f189a10782056428782170d4237f4314934906be0c5c1eb8bd50f4a036449c81c30a7a1afc5b0468b801a01944d082170fb2361494383d78d160f5c33c82650e764604447447b80ca00346788bd708f62f4c1b28be30fb21b4c4d992831cb621145e8447b88f61e760408641aca2085c94c80db01ba27d4344447b8f3a003403282170c822f645ef847b20e11e76032800d17be00340328be50f4e2f8c6788bd70a1e1e74acd47a7801a01943d385ff17be1f6410b8e5b17b21eec23d858d2b4a43a2422c00d19e201942ff8bd717be083c3e8821717b21eec497858d17b920ce12c92828e43192c3ea89f113a235b21f3c5ff1c4e213c71387d5119a22c4390889d07ce1b8a092c1092c8e09441af83590f461ec42e9880d045a4604092481993de0c3a3ddd23d2b124d020e1c1c302111e9e032800d0da51e760068cf100ca2f5c23d95e517b24c545b046d38fb21a943878e2713411a564af830e8d1709246e6805b277e018a1ebc2491b9a4a8c994897d07ad19063ea932e8a2f0f043ea86410d450ede6d18217158d04961e0869b0c860354490840706c101960928065042e4a6406e8517247a5bfa092c0651d9e09cc422406580ca1ba41d2806580f601d410b827300ca1a5409282512f465e6c97b80df149219c2092c27300ca525c114807b00ea0edc0ac81250d164bdc06f863d0136245415f8a07033e547c09688b106b91a2e1db8065045209cc99885910b0e29bc0ac821700ea01eca4b868b0ce2561c09688328d1709cc99887090452036c4ff4125876e05641398065292e)) (q (ReplayFast.packedGroup 6 0x2a262fd7271536264a5adcb5b0a9e150c6a54a1f8c322a7a2e5cb0f18be315c2e58c6885f70becb05470584b249820b0c5930e0a0582028c051143d343e6a6959b1a1d2d9e3d18b669af73b3c92f80f695d308345744d79973a2edc1b28ba09aef05644908a1e9aeb0da41b38b249ae707fc3dc883483c3078467c4af788ea490457b4d7185ee09a26b7c25b140915160d585449ad7281413849df93ba0bfc0f989de9acf178c23b4bad975a3d1c8508d63897a420a5d6d08313aa3ea21bfc37f1fc9267601485e31339106620c8bac8bb31764a644bada1462eb48414d5fa13a5dac755498baaa2262a582cb051e0901ce01880729abb2baca684d57899a0aa26aacf2b2a323d0a6a8c3fd1d592bae9668aea81cf5d9c07380eb07e10c9e4ee832717d12bae5758e8d0b0e570a69eca4b27ed01a6034802893b327640504be992760bfa2a2c545168d2d6e5f48d5096a308242bd454596b615145a84bab95d6490225bd085211e12dc84444b9ad2612e4ba14af788e611c4074972495d74b3474689dd2e920bfa192d36906492a3649d91a8864b277417f81f9064a24ea383c489090e2c022f1c0e5151914363d285e283df07bc28685011a7906fe1f48706836b06fc0da82009597454c8aa84cd221111865da8ba115d6172c5d5445f88c2117c56584cd15ed2b2e22f8acb223d02860508c229a5f056c27b8bc98f4634ba230d14108c24494258916092b325646864bbd979215145de4d2f8f561ec434a4b9f825e458a5b3c7ab0f621ed434a4b3da85645fc62e424183de090257bc4b7222528ce7c491171ef612ec7b341a7834e28cc569c00d00121c3c0a04acf9766029c5a34a33946619540d385ff136614445198acf2e7e003ca5296fe959f069c519869913661ca439785110be6194456786191aba0034004869908d6522441983b302920cfa567c1232dfd28ce0d389b30fb21a8c8d88acf2dfd24f62c186348db724f478c8f1c852f1b6c51941ad852e06b24fac0192a3d1eee2a88b6c8db71eec1b48363173d1346268801900361b6a1ecc20d07b1069e0d39708930733e466783651a5d233e7f48b3d0b4507060e086a68e43316463c8365189d069e0d389f50476069c19b817b24a21a24a5c872110d2144a390c1a7065627d42fa8ad30d1246b4a5c925102f616fca44800d00125bfc46786990d36260c1d987210a25260e0068009128a258454884eb0245233e19583390b7e0034004880d2c7a233c3ea857123621a8c4c186c6919f58f44678a629247248c5bb4ad393ea2b4c11d81a695a7069c4fa800d001235542fa96ff001a035c91e867715ed27d60d385bf13c3181c2ea96fe80d3271c03446d39242477a0d3cad30caa27840a2814b19fa1b4c4f0814905262b4c32a89b302de04d427e880d23be003400483ad01ee522405180b513ea2d9c3ac8a33156a06b410285511aba5bfc0c38181034e203c45f95e72e61278656986550d1246b43698689235a0a4c5698655136613f440691df001a0eb407b948901862d9c3ac8a33156a5cc4449854f0912230c3ff80a3214a27842238d6895a70a4c00689b31aae05bc0b48149028a052c67e8d5d1a8a2b4a6aecde51be210446b24d5785261a248d68d5d15a72b4c14980f71aae2d9a6aec293001a00246aa80d715a60a4ca4489b301ee20348ef8b672dfe17541fa86a709ca48940d64d57a912203422891df15ae3f126aacd492d4d169e4e39244812f025c2d34d4f8026564a674c45719d211426a4c0bf0166271a6a3c1691a8b11a49ea48a9899a1d844544d4384165a8269fc9ef0d4534ee3b784f0885b1f142164d2585ca0cfa68fc6111a292c1678884171cf92bde6c880d72f6e0fca454c8a911f52b8e7a88f3f059e3b5249ccaff15c62c1449c8af694a300340048a5113dd34765ef848915e12d9e8358e97082241c25b1c6111cc101460fc805085432d8c1508b66985330a46058c2315fa47b460b48a9910222a25f4c5491a89278605693af019a2fa2329c9e10b46292c3294d158b6637ac11c4d0788a62282657ccaf1cf129e633c8a7899ff03040264cfd8cf2290a678d26d0ee11f062d987c10469048eb5f812299d310dc2af48bb91763f12671c5ef18f9034e1b780d3046d2aee2f98abb13ed295e2ce8a5698db3a346364cdb829205ea26dc15b0d2a136c3d88e392b1933662a6934a99a749f4b0c4cc78a1e12241b2959a9987056c9fd940304dd32feb128974983b08ac60e4c1f983e30ac2808c22983f140c2848c1e880708ac0238093296e271c2014af583d64af23accaf51605189e3ac8626995f0a5c284850d19b6342a650c66f11252f665ef8be117b22d84bd78bda98eb3ea474f828120e131ce20485a286bf24841af4c6da4c20fbc76185dd06bd317634180eb060d314e2eb8d9286b724841ad4c1d983a01b2625c161233930ee7548e8505a239f260ec61f0c460ec236dc19f030d0e1e1c3819e8dab1b6c2bf86d4983710e42264c158612471a5fec6fd17f9304e0319328980f46ec8bf84f309ea177cade4bff8c621a425fec6fb01a92ea6509847087ef11742a583f696bf33fc2a78ba092bf257c262478da46e11d2295c45708a214ac3c64a9b8b322a6a5a0d4491865134626883f492bb242c56e48b18f864d9a2e6cf351f99120e24185cd16b6121468e45cd8902) (q (ReplayFast.packedGroup 6 0x127c00e833316220e7c123401f804602f410b810b018e591cab695510212037427e800d003e1444a9e812901de0432094c02301ba02f4084807b2c8e085cab695510216036c00f85112a7a01d40068b4b09fa04a200fc0dd03a626bc06e800d17ee008c05e82170216036c084817100f603740068bb92bae139400e801f06a648943cf83330aae07fa0e9c00d0046037405e810902e2074c5fb4353875a391a0e9c609177213947a390a72142358c0e940ef801a03bc2708b4f0c750afe5b88e08848f18240e981ad20f107fe32d8b9b08a904a62d083532e5e31acb6587cd108d04363c88cf3177e31ac9428c2b183224045fc410194ca2b2455c40dd8202037406d81f901022aa2080d1910047008c288810d010201ec08082470b0e532415f41018202008c288810d02e2020410b800d025207cc0ff80df01c20edc2f2872f18262f6456d8f5b09a34894254833e876f0434094802302d6144410b81ff03e6262cb6742a19b0a55fc3f3410180461444086816b042e0a840f981ff1316040415fd55b2d9d0406011810d054205ac288821703fe07cc4c5810101be020400696cf0e522c34b058f132e22242454f42a18046144408680810252556c1504129842e042c0518023021a05c40b582bf0e5e0934234833f045a04a450442bf8046144408682bf0b2e2a0a15fc10d02e2085c08580a3004609340b584692a7a1444040807b00ea13f400682bf126e282428c851b060655fc10d92252d9e1cb42ec8d3b09a10b5611482d4869b163c78942a1ac96161c54141d3ae565aba011c00d021a0204304817102d6144c0958d7100462d0435983a32b2e1e946ec81d316da0b541508101069a55fc2e2917514aa24c4519434d96da2f8c5b08bdf17a62f9410486f323c10a8608683a3077a05ac15042d5844e55fc4d042a1926e157c85f41d383a6319c2438c688257020403d8217045204ac06f8a030aa65254b4a8ce282570204a4b822900ea2454150826f22fe164c2ef812b09f50a8604094970452085c8e3864102522354545421b977e305a011c10d02e205ac040807b09fa008c11385c522ea592c2c4858b05420e8c195838b043607cc06d80e10202280c4ae813284370e8c1de800d0102182410d812b014648945dd972b0a3e41e2150c10d0102008c2e28d710a260034304817109fa0a8456c9224854318240d68b3d2e5641e2011c10d0a260034040860902e255fc01183a30542038400f96cf2bae13943cf92248543043401195970f4a37643de83a3077a003404086092afe250c6b8816b09fa085c10d884d121e028c0c0838b076e28ec73582d5054240e2011c00d021a0204304957f1ae2008c6f88de10cc2121c5fd4023801a043404086092afe144c0b8807b0046037c0708101003e5b3caeb84eb09ca161c2c892252c163c4cb2a8217003a1ba4aa14023801a043404086092afe2a9c4de834d136e008c4d589c106ca1592553c10d109a05ac00680810c1255fc10b810b08d235c40b884fd141204bc59e9699154e299416a92850cc12cf63048bbf184d1e363c68b3c8257085c48a812a984f06b460b8ac920f1305e61196cb18151ace0068b411ae222ec83c46418d66471a086c2170c82144408693bf2c92262cb7f4a15942a0a72320c641001a1824b84401f9846305c6138b6b184a082400f4aa9aca22aa20e9cbdb03a6319a082c217020a037406d959d15512db65b6854d0a962e2a518c529089905fe518817e97770edc600818316d52db663d8551170928ee5f78bf9180630cc61a8c3116da199c3798a3b0da22eea6bed0431f820b348774c6b986230449428b6e94275884ad58a128d0b1a14b2e44d5a1ca13547ac4c4d8e5e18220e9cc41189a074c6354d71a4c2361428945a18b42308a4a2c32f1289315e63396cb18ad352eb448ba481732d9c27d40b1816202e44e34d0f8a864eca671c35906ba177c9514bf78c125b3a5cfc2c10b2256c25a0d57d2b3e338a3abd45f20f519c65cf8454860f4f241838c5d2d090dce09783728a631eac3d08bf686e70274298837281370f04338812901350e1e9e482988137026c1c34533a8f248dc16287570a650d4e5f78c2b17f20d4c60c4ac98be217bc6874ab9ab362d02523cf2915722b247944303810252549248303078616445234bbd83f204cc2f145ada1062ef4851449389263e8c2d6908a98c753bc7d84bcf8fb22f3a12cc25927d52ade0048029156e0312630c4cd096a42d2180d2cf131a0c025e7cddd0d492f1e04780ec978317044884bbd89923d1a241c4830da202a25ddc5512c692d6e5ad86d293b3429c7d4828320e11eee4ec87bb186914363d1850c84cf099c4d840f5841651c407a4bb18cda4b3a5adc88f14dd2b2e85784bb218528d651a88448cdb07ac0fc866d02f12ade522813292bf13f44af410793fe041a1b0c05f1ae106fe33f81be82bf057c1b04aa38ee62ada40ac1f310290bee30f82fa909308b442449db8012003455149bd801200344de490d85be24324b4c7b112d1235610b88d483db07b4b3a488f845a223a092c9db02491986aec973087ef2ec41fb8bbc8b0b1984331858492832ea423983210bc50dfe565837e815354ac05489409243235c36a454196b62f1c5e7854117810146490805096232eec519827d1e79121663195f51622121463040a9891a) (ReplayFast.packedGroup 6 0x12dc6308aca869b21b43c5432798da312218ec04302f10c0e38887170e2a3fe212cc783178108c62de830f147a24420a9c01d008a0a44b5c40e3a7d65e72058c5c30162246411889ff13f619e4340936b27d602f419b825905fe031c07181530d110a8683b8f411e0641ac82c88ef20f9054e3d887ad0dc20cac36385c30c2a0d6c3c483af07460cdc31491752ab628644a684a309425cf423085cb02a6029c2cf42598b8627fc058891913f608c433c80bd0f122432058c5c3016201141958397034e18f44ef40b18b8602c41cb82308163170c19382b927d602f45218305032a02c40fc83970c7a0cdc1ca813304b203542518e4684b3290c2e183270162065418281f92e7e0cdc09983970c7a0e5415c93eb017a17d414d86a50a1a391c24f8bb8817b096405e839705c1096692985c30462557c12c800d1b220a84145839505c229fa150c395123109662e1925318be2a6ca8689dd05162362118c6792c7502f64cb9253075e3644ad1828b01030a34b84407b96fe2e1405e850901022e1ca44807a810302041d1823116ee2e2c00e8ae5041a576c464887b117a47fc3e6856304b22e043859261069a092415083032b221e644818b7485432e2c1188b7704b22e04afe8b790e821f3400e8ae5041a576c464887b069a08648e3830907820a845c488bd10ca2d848f8831d16ea2df407583790302466212cc23116ee2e2c1508b89003a2b9410695db1186237c46088f50d9a37143e38b7516fa1b4436586cf04b20a845c4801d15ca0834aed88c30ffe2304444896f12d62d84038929101f210942c283a686070e2c4638b7906065242118cb8b05422e2400e8ae5041a576c46088f516fe0074572820d0da25ad4118874116f60e2c5bc42a1803a2b9410695db119221ec3e682a12eaa2dea150c3a3003a2b9410695db117a22cc464887b05422ddc46088af17160e2c5bc874117161f6c10c83b911661f342b18b79131e2e0437c935111960f84333866516ea2df47e38427086e2e0ca238ef485430a84a9e834c85434a1c15089850ea21d3c5bf8b7917065ab429f89131b922e021a6cb7b003a2b9438e8b8a868f26143a5874d11f2261a16ac73317fa1a72150c34717120a842878b8485432e141508b870cf22dd433b8b7d001a2b9416a83471712197c3d887c928c64d9c46088bd11ea47fc44a890326ba5224124840b16f6477c49142a185aa0d1c5c4865f0f62237447188c51136007457282a109c655145c083e127ee13f4bbe8b8485ab0b545be8677170e122c00e8ae4868f0d1c05ec0bd17090b5623f847d05a90d1e5c2896d068e14f41a98b87069a19d433987ad0f4a1b8cbc0864b0d3222da1a9c01d15ca08343d2865f0f6225b41a98b7f0a1259bc2f287390e6614445178b811b8a2df21a9c347069b2db45bf4347803a2b943d2865f0f6225b41a38b872462179471287330a222e046e28b7d0cfe19ec0364347868e1f44a9e8b7a868f0074572867716fa033c33c8b75041a197c3d8892f2aba2e041f09614863b1f3424092dd13a10a865be8677170e197c5c2820d252102f605e848905410c0e3338b7485ab2e1c150c00d15c9091e09b847684830d1c873421b8ace113a10bc037102107fe26c92c107a507ee53a957083df3c84561874883a725d497094168367134c1544193a0d627547d0417d9f822754872412ba11e27547da40a18f760282094c0190022020e00e8082821717fc084c1ef048104161468291034d03b6009801b0105038602b80ec81bf07cc5de40ddae46423206dcab1211902f62438b8681772e8c6a540b180420c74a8f4081970a01eeb658b7a80eb13a449a401d803a02ec40b801d0176020410b800d0f3a1d1c058807500f6042c00e821703f2036c4fe817880f70074006879d01021d1c0588a0700f6182458681fd042e05ac0b8884d0a221ca435f83c32aa2280c342953d0a8e1dd44a9813307020eac0c940b1801a02043ce87470209020600e80bb0162007410b808102e2059c0e586bf0366165caa8821d21310206058801d042e0e54b2383ab0102042c06f83a102f202f41978ce30606171428e80e1075e003406e8e730dce1c9c39682a113863c4a06ec00d2a123c4c35940bd842e591c0bc84fd001a02c4040801d00f60eac1d0810b075e02f4501839501ba0cfc18c813106064894abf821a81bb02c40408217003a0eac08580e101b6592c8ba8589121502f61158227069a0b52058d42d003b085c006801d016207ec6e68dfb01ba02f404086090f6e05e42de833d2b6a163460f889d04ea0492058c0bd0162003406e80810e8e01ec00e8217021a0422058c0dd017a00340408747003a085c0bc80b1003a1cfa086c1550f4d04265018a090ac21072077c359168a4d2206ec01d083102f610b801d2c9205f2011c6c317b5007e21783f4803b008c10b80bd242e205c01180bd01ba085c00681092c8e55b4085807500f605c4aa880db003e0074288953d13160d4c08680ef1b0a5b3c39781290d0a151c53d9224825333cc5478363199e33442408cc881df085c08580db021201ec03a80ee821b04346098adb1f32151c172852a821b02bc077cb4b292902be83890a704fa403a00ec01f004602f410b96472ada554400680dd0c12008c05e82170216036c084817100f6591c289812b24c255fc11380af06a6)))) (q (q (ReplayFast.packedGroup 6 0x4a52201c7650d7d036606c8424868b1bd46bb42e7803a100a0c6c0d9068902f617380bc82ab05540c642f985f21a2a305c00d001209246e687d5103106f602380c5037a03643054711841e007457446f3845a2502374c2731af507063bd81c08dcf1a5473746d192a22562367c0d91a891b3633b8a508247175409146cb845626b2361d67f2e961d8a35fc701142d1ace2a793870772482c45f8629053e203c9cd82ea8d2b1a9403e86a28d0b17fc387467f812e0b0a10fc8871c1a20b47cf9067043e3c02290c0e10a4119ee27580e68ca70aa4841464bae9e0a722b3c5d70ec50fb656b845084370844549408b81fa499c04541038cf61a142b3867f106a03940f9847107d217741f685d50bc2217c6b985930b22161c34a821b0cb6194c359886d089e157c32581028d6719fc238883501ca0fb40fc81eb0b2e12ac0bc867b0d0a1a542c385910cfe35cc42f84710bba20d407285670436196c2f085d507da194c227855f0b2e12ac164862907d213f4278872d12a6478c14a957f175a2a5424589388437502410d865c8d2b19ec33f847107d20fb42ea8bce8acf19fc23883ed0d0a19ec41a80e507d217742ea85e11ae62f3c32981eb03e6165c2c8858713fa073c2b38f388d0b19fc23883ed0baa178432984508cf719fc41a81f903d607cc23883e90baa178442f8d73052a19ea056c489293202b233dc42b0086144c0bc465380820a54041464b852a03b21c0c381067d18f619f95bf2665146e2df851a8c77007457845d9803a2c1a2b0c54713650f5e446808284b30dfcb8741f79b3e0b0a0e5c2950b3a5a3203ec1cb089601f20e5c10506fe07dc2b086990d3617641eb800d00120dfc34d86990bea17fc03e81f704b216ec0e587890a26157c381893e880f53e46cb41f7820a192c1eb807d088a1a6434d800d001207dc41a8d7303e607e449685e283ef1954082800d03ee1dcc3fd8df083ef1a6c34c810514d60f5a0fac3f91f4902fe84182a91f5101f61bf80bf00320034004802100221a644ce923d07ae17fc34d8273020a01f42338feb04e602fc082807d0c8617fc2dd86990d360dfc00680090d2a144a03ec00d0012008400c80110d3226743288655077a0efc3d78de5087e01f455180b3076501f600687fb214a370c03e82a8817f02fc32a85ff0bea16ec34c869b06fe003400486430ca20f5c289815b149607d406b894b089e391c41d81f6842742241548fae817f190c32a85ff0bea16ec34c869b06fe00340048513020a08440ad88cf149602fc4b0800f003601e44a582c5151a23ccb2081b101b218ec50a41f58caa02fe00680090bea16ec2d186990d3607d40518105017e4f541268a6a817f003400485a313fa084c2338407017d07d631e800d001217d42dd85a30d321a6c082821113fa073c0fa8a6a8c9701fc026463d801a00242fa85bb0bfe1a6434d837f0a264d5c525896114bd07de24e81f70a6d18ee8e3888f24c118562dd8cf08bb3101c1eb45ab8b82019c2f083f509d60fcca6982290e5a15b42d186b70d7635b434185aa8b971ae403a459f83f20d744c64307a7923174bab83068b1f26e405c4585943a54522b2c0d905c6052421282e302924f540478047114a036420e89b2878302cc01442a396765c02127c7d90e6903661e08dfb066e36e406c82a3049e379419d8aab1c121d0c26389d48783379419b8db9007e0364151824f1c7e0cec6e68171088e253c55588e1105620a4413888510c2234c7048ddf1c0a37846f69517234623ea06ccde50676036419b8db91c12355c6ff40d984e638fc19d8dcd0f5e1ea41e087b50e86494c3c580d902e237ec39a8e091bbe37fc7028de106861d8438a8cde8ac70dfc35145619b9a0924a5541e39f5e3c3c16890c080fb078c03e8c7a8a7f0984369413f807a04fa194c5bb2e4e0ca4300452bad0e16f435c89ee89831ee43d287b10d322902259c17b05221cda248c491099e132485b44919e9613047a64481968e4bd45964473803a00242028a2688bf039ca1542fb88e20bec23944498966124205fc0bf156d008e789802286531cc43948a40833b32b46988d3519622d320cdc19d03360ca20c4c665090206220b0c31b02c10c760f581f906390dfe32a8561020a0dfc2b0853f0d361a642dd800d00120f5c321846708922f2429584f288930dfc2b085f50d32048c200437f8ac217d429f869b0d3216ec00680090c32168c233837f246e2a4404f89f90d2a039ca1584450a66110a1bfc5bb0ac214fc34c869b001a00242fa86190b46119c22985ff04e61114224845f06fe34bc084437f94d22c3c633848906fd1586006853f0c860e7434d86990012158451484530b9d158634d86991cde10021cec69b0b760034004839d0812294c3034553af3627d4629453f9be237ec2068de48a5717540918a770ca5147e8e089211105146e14683748a3316f4a73450d826a05ea274c5b700620a0411b44e3803a5ae226cc2751b6d12de14784a380b61286020808288c3016c041442582de1092213c01d0286353a212c01d1a8d102e113824504860acc49289ac87a7027442643c3808256b40d4887d08550ee63a08e64874f16f439783a711410ca6014825f065106360a1818c876f1de43b686e50812180a1d3c7790eda114c639435b8f160d343a6874b11f1085e10b83de86a7) (q (ReplayFast.packedGroup 6 0x32041f0801d163603fc4478ca90fb217fc0ae8e21194e144465191971a2e327a447cca707c254f4444c01d1636324c1e88c9310ef0f842818ca30dfe056c27e801d16361a5c65697ad172221160a491d2816f0f8400e8b1b04ca1c04653953d192602dc65483d109fa1a5c65697ad0f370eac5c840b787c2329c132953d19261f4400e8b1b0912361413092870e0203fc2ff879b108a13f428886bb28c6328c05b88bd290e225432f8677193e033c97247c987c20d8c6408701250e45bc0a7869706122e4464381fb195911fe35e827c88471ecc0ea43e187c2327c6558ca708465224649801d163611fc28796ca884732ac653850f08450f8665583e10a1e329a1f0cca707c2108e65488771956329c211839f1881108e2f5801d16361f24a3188c311be12245ff83a319590f8633b8ca7003a2c6c65588770fba1a545f5842307c224cc23b4877803a2c6c2448869ad96324a0c4ccad193e18c40c4485f8052127c40d4855929a151a426c07b040e081458545cb812e0e1208cc1190b9511ce08c84728653046419447b382321eca1e9c11907a5025e08c8096874f04641d343b782320eda1cec119073908c608c8230878704641e1401f8232007a03ac11900e9212e08c8a14908f04645e041b5823206d241dc1191a5d070608c81c09067046468341b9823206e240cc11914ad205e08c8c12902304644d2478f823230720e2c11903891df608c89c28a6304642984775823224d20dbc119036d188608c86208e0f0464419461f823224222cac1190ee915d608c89948ae30464456456f8232213224dc119093515b608c88688a8f046442a40638232018a10ec1190439061e08c8186885f0464217451d82321652278c1190ae1137608c84f089b704642b744b5823215b2234c1190a8d119e08c851c88bb046423444538232119a219c11908a510ae08c843288430464215441d82324662204c1190839101608c840887c704642024059823201621d8c1190761048608c8120861f04641874201823208021e8c48d2d950f360c28d0e869f04643ea874f0811092e22e87d923621a84bc885ff079a092c1e686a12f2217fc1a783d117cd0d3e1e686a10fb21a8c8d885ff2c7a0f44607820d0bfe30242f2834f181a0f8c89c8503125e225c44a88990f1e222445e84dd084215d425a8c0a869f046400680090bf219cc3ec851109b60d3a1e8c0711d3d092eac482510b1a36141258cc507a23302125c24b192a325c8cb8c908497187c1258c09232e303a30fcc0d0497092c80743cd801a1a84bc880090bf21f6435189ef166246c45958b190dbe4a2c2f48b25079a2cba22ec00d0fb246c421ac87709123b1a1eec05d094107b616e81ec85b33584450422b8abe111c05541ed803a024ca93809303da542c161801d04560b6406b94090c3e1baca5f83dd053a10d21eec45d0d7e069c1ee445d82f61ad434482731b2a5b0cbce92a7299a4aec1fbc3f728a21174695854f1a4d187e00e80930456502416c81ed2a160b0c2de829d0b7a007406b843582f61a243cf843504de063c28944358efa3aea115c1ed2a160e54aa041ed8232024c1158435042235241ca814903da05e45b282c4886b007404993d7281205ec3968727023210d430f8abe886b024c11582c300da0ab421a467f8a9e08249c391fd25d519f6267867e895f07e4b5544858232025c16344498e0e2bfc2458c3084cb54f46c29287065a09940bd8511122d099608c9287065a1c040ac8aaf065e0c640a78d85003a002402d826504a207644228737076613f4288817309521474242807f0f76100c2f1808f16761122242c05b26621284b9392251e262b8462b4265a50e0cb43808159155e0cbc0a7801d2b2209940ec88450e6e13f428884a901ce48945aa8c2901522762132c4af1b0a0994380959105da016c0ac8aaf029e007458684a103525c3c1628f13259a00742428b0d094206a4b8782c520ae42a2257c7012b223614132928702b21f6425785f9083e223cb1e40b1851602c22efc67d1611099e2ef82668ac304642b0434b8f560d2a3f3c11902da10123edc01100421ed23e3c7dd0d291eee08c821110951ee616d80b08f6f04640bd807f15891ed66b78a428f5f05642ad47a98a9e45da3d3c11905d20f0a13ec27d2afd1e761b493928f33046400e8173085509f6139827d008a0074b5c96ce8f2319b48d6478b822209da13ec27d208a0a1c13d901684fb3a44753827d20891e0e08c85bb0e561c942fb856d0dc6270a38bc94507651b662cc811d1ac10beea158a9105f519fe2668f52880f572458943bf823219fa0bac07902e9048e33b81231fdd0c0e1818e1d1f7d0ef612d8be8857f09cc3c0957e8233379408c840f1be1093603c807f005104663c18d971c02093405182bf1bca0efc1de94bb065e37dca798e09023216d48e0888311ae04fc36c81a10ebe0ecc164832b2b8a36e215fcd971bca0afc6dc8aa32b8a5464a898e09080e1c5ca608dfe857f0afc6f2424d9bca38fc12682bf86720afa3c1cde51be210442068d6502e237ea3b9c4d307751db608b81388ea3175c625474789ca53aa28bcb670a2d1d0e00e82d88d9b1b34b52473f840e543a39cc4c51256257c26791648e2f37942648dfa8deb19b418246bf8b264a2c13746af803a54a2345c01b0026020a212c1170d5e) (ReplayFast.packedGroup 6 0x157a1dfc5fb02c601fc03c817302d601f4148819303ae0bac04b8377029a20342ff95890ad22574b6141d782e601e403f81630bf602440eb8377801a002433b86790a41075e0c9807d02c60a442ff85f5029a01fc03c800d00120244014880d2c7a030c0eb85130abe127c11541d780fe01e4014844d02d605cc0b880790a260ddc27d9581031204b419f419380fa203414791df00fa058c14884fd051e05c40eb817f291201e403f8273001a00240c983bf093a3cac7d18fb504ee04440148cfd01220fb224ec147046e46d424e43bfa44a5cf431e83bf1e2512761548f4313522ab400181a1112d12168358fa120fa06cc7a04193852217fc139800d0bca12143fe8192890b121424e8d430912316224ec48918f112162448c4e83af05c4148827303ad0efe04895b286ef04c419f41939e823e8483595c5032641f40b18bca83af420c7d48f47055216b42698163215506f67d4813b1e8d059652284da80c7018c14788a2824304840a1c07d08ad018e09081c10bfe01f42fa816508ae05a403181f3036a050a031c16f001a0024031416580fa048421b845080c715c403180e501d627f41388513028619040c48454828746c43ea855e824317fc2fd81c1051a0a3c03e85f502de144c0b2816908ba0034004880d024203640a181bc82432034289816902de117402380c303ae266412d8a05024e048407584ae83af0034004867313de19dc746858f075a12743664165808e097c0b291c708ba21220e3c2c9038e4f5c53641c1851e26ca0bec0e10add058e397816303820b620b1c5f5052255d400680090e5e16f4289817d02b601fca5581d72a86058c41994bf0f461e84b61958106ee06ec5de81c486ef222c2af417d82fa075e45684f082fb0a44aba872f295652240b9807900fe144c0ad926100fa17d4139800d00121a1c27e85bd2a86058c41994bf1142542c45687bd0f425b0c29b80e3077e0b241c983ab090a0fdc175817d01460244a41818106ee35e40eb898286ef3ccc7b4859b273e208c308810f2082400c1bb904e82fb13540be43bf82e6002435a8859077e086c38b44f18bea0034004872f0b7a1f5427882310d72397cb6148ad80fa203235ac091156d13ce2ff85bd297e228435484f32a8601f413990b320be3d242d98117007608dc411810f062609cc84284111d420aa4839828f06862b02279c27321423d1c09d908283eb266c7d4416383ea13cc33b85ff11421ad42de94bf2a8617d413981632db6042c84a90ad20264184428907489e719dc2ff88a10d6a16f4a5f828f1d1a07d4279810b1d7107d633b872f0b7a52fcaa1810504e60cec451828f1cbe2a3c0fa905b210a402c428907e83eb22b40fa8fa8915b0aa45308ac1104620bc45683f900aa0d0c82e48ada12612f47a248a39322069a44ec72f12b6228c6ca83a6913316d4b9648978126502244ac881072110e621c8ba88af315e49819306911f0574b534889801a00244f740ff85da03fc4fd4253a7d2094a43bcb41080e429a434cd4902f120de4a194909033250c9e841e5928607923bdc94311951dbe3bd876f061d071e0e39444828f051c5398fa2828f00fc01d8f42828706c40a381430422023c49d89fd07c62062135c05b234209aa032c84900c920667c1884a8fd708440e78d1903e60574928435b8fa60d6a3e4c5c31325101e2038489091631da0bbcd19042205dc0e781f302b90bf617e88188e73018c13744b989722fd4b49467d88aa48dc78940b1816245d2262c95f098a1ce433e8f7e8f77318c3898ad12da50a2e1458fa88a6f14dc0f8925102ea01fc40d47a7952e076c538479b8e5e0dfa3a9c1b707650b861708ad28ea3167c8d4875085c30dfc34c87d90e5212d400680090be611ac38382e10bfe4a1c1808ced0f4e069a301c5bd0866168a23fc9a71ab90f8650585bd2f1a0f842d14091811e02442b7442f894609f220ec5c10eee191c21785a287c3185c1d843d384ea0aa21e5c01d0ac90d4603e839c813302641e9430d8b7a1cbc30142899d1e3f5a120c17113c106261fa846d0839057600e800900fe01e43dd40b7803a2c6c05b84fd194e1224434953d07c102de1f0953d016e2fac1f0801d192605746208265136632040d4949506c609f4aad83c30fd505760c4815d016e324c5f583e106c61f2464082511b0905760c48c9302ba32b43e2801d1636082c05b8beb07c203fc1e5887910e620044748963193e04dc12086c907621cf43cd87c50ece153c6534241992600740ae8cad031209041f08b1b049e0eac6548ca72f5a2e42120c5e505921f1400e8b1b041602dc5f5807107c21c3438086ff0e4a32046518363079621d443c883710b6204c1448351045e0c241d5833f17220e4c09a8c8703060c340d295190481062605b8beb07c248bc23f87a3031111fe05b8c9317d60f847108ca9194e17bc43b90b883131c0423f415d875a02dc6498beb07c209944d98c8106c641d483583fb20da398c34b40b782ba32a46538889074602da0aec0b707c2007458d85ff2912324c653848902ba13f4b65415d99ae0f8205bcca7016e31041f0815d19520624a9e8c928313007458d820d195a12249ad8b910c6251046528fe907c203fc0c4904726e613f43a988f9245d057600e8b1b09120f842ff948919265b2c27e85031c421bfc65140b7816e))) (q (ReplayFast.packedGroup 6 0xba151c5bf0c0a1754151817108010a8e00e85bf2cba0114b8f8b3b0c0a17547a382a30e5e1002151c01d0b7e5974022971f1676420c01e80ed0c0a17540fe870d215616d44f890a10932100213dc5bf0c0a17542c68771003a07f4b2e822711ca0a8c344817b15121cbc59d908320e23a7c80790ab1e8e09ec26985a0854716fc00e86050baa597411381451ace0a8a1ebc7591aea12421b8c60700c61802182c319067d0c0600e8b3a85630a0483e4235a7920a4a118c6f708e1087e417810f2a0a501a084c371028e2f444d48979287e087c1ef41058cf2018c08289b3111a0c043ea87dd0f46003400487910bae368c29a855b141d041611883010f46018c0828679001a00243c885d71b460ac4a0587af046a0f5c020810882173ed4a8c908e82130dfc084810b09ed0ac603183010f461f7424e87910bae368c11887d5020a19e4330830518a645fcb53871102f60a7c15893f7052e04d40d6850b09fe153467593ff1a81127657d823087af19e403183d6846b19e4a05800d00122bd40bd92cf056612aa118c3010faa1f743d18679001a00244d9888d0f2214d411887af141d08c6336867913662234006806304624b3c15982b50012175c16486bf0956168c2de891e846308c437a866d046a14d2182c5350f210c061bf873a820b12742f981050e02093c3c78bb0820b12742fc85f300c619e4006800906021e3c2e78981056a041429a83d7063a0c1224ec6790281022e106808a89331444921449196062cd41b18b2888f30074577440b803a2d321f9c5d506950fb63bb830e87d7007400485870b2214fa1a5c51900c61a9a082c7d90bf217cc2b083010696188c082431f84ca154a188c4872bb500e601c8033007e39ea15ec4d321150ade03186a0850f28e4234427983ce3b2a11ac25100b6102c8d44231aab626ca10ed01d04f2433a109c6570c8e21520f1c2192775075e85382871d3d0756ba2945c838f186c71b82c48383016c13e41b5803a00240ad91fb245605e402e81a903a9064e62c8cbf1885053663b96cb18b5050e399886d0e021af2090c0412d7104164eb82c481c7015c23c407d9e62134c7f8406381c6041403e806304e63eb47a5908702424acc25e84910f0e13ca090c2a91f59038e08280e28217115c35187d5126101f608285fb0bea018c03e85ff04e6042c0ad812100f2038c0bc81eb0422050c1f9880d27ed050e8d892a70f461f5491594bf0abe0fdc9598212827f02d44664121820a0482071c0e30243018c0e0829281c7038c03181c10bf601f42fa8273001a002402194c9021642ec8099075212a04842c1860d0c1e18442d1909f206a1ecc09f801b19fa536c1b8831f20c20d0c02a8831062104fe021884903aa418442890ac8243003434390bb1f5a04849cf40e380c607042fd807d04e60034004868701c642ec7d68121273e18343078611213e40d404f8293008618dc28b805d03a904860e3944481c7038c090813f003248f40728d68827f038c03181c10286049c09f807d001a0024014804708a1050e2fa80e30242050c03181c100fa13dc3d191b1027e0fca0a1c1f103d207e46b4821c8243056c07180630bf601f4006800909f213d43d587b112d22d9c38181211c52024c15b82bd08aa49340da855729120eca090c00d0012018c0e084f5024204fe03c82928243075414940e380c601f4006800901c6011c04a8121101a1c8a090c0e3012a003400480471372018c03e812107d62034478802882435624b8b40e380c607042ff807d027e038c56b812100c6070407185fb00fa17d40068009013e49543128633152220ecb418677029a2b7209fc0630bf60034004813f0c4a34f209fc5ff00fa3c4c090c2eb0851018e0a1807d101a0484031813f04e612e41548192824304842ff800d001214ac0eb4193820a064c0fa412180c6041403e8273001a08c409081e30fde54bcb9e8212824304fc031810504e608d415481212e790c5686482cd207908d603e813f020a064c3438e851f663ed401988a90b06009a118c68700fa064c082813f046208d47428fb31f6a00cc2be8881113108de1ff8fdc846b041411880631f5d08c609f827313aa050c11a807d020a05fc09f80630bf617d423d827311c2209c4698687046218e211ac07d020a018c11a823702423e1211bc273027e23844158885007e226411a810500c604847a9423584e604fc031807d1236275209fc07d027e42320a1c10500c6048609094aa827f018c08281930bf617fc03e85f504e61a1c8448fa31d3216cc018814307da08dc4a382350c2240b416e813e846f09cc03e810500c642247d181931d3200c40a183ed0b6617ec2ff85f505922ab411b813f801a54bc7a18fa30b66422400486871046209c087889f11a60c5431a875f297e0cbc25c908520b6434424c8549027d0c567a185830c1a168caa086bb0d720dc482d90d106290fb67d185b3001a1a1c84787610f822ab4a978f430fd220a441388d711a624f48c1414380c6050a1dfc0311d0504fe8db813f1f450dde2698fb480c701f41bb91b10faa17fc289815b0326069c03192450d124a9c2af43778326228a118c60d1009075e2fd85ff001a002411887d5297d064e2fd816300fe01e40b9816b00fa0a440c981d705d6025c1bb814d051e0efc9f582eb08ae11442b484372d06) (q (ReplayFast.packedGroup 6 0x46c4b8f81230c321c1c022833e823b018ca9e85f3003a00dc28894c90e5e13f401181a90bf21f64004806b086a0ea4514811d073a5c445ad865509e61d5436085352f3e0a8a08ec7d907525e4438d817c80731abc0174037803a0dfc3ec800915761a8a011c01d00c603b40d48043010605b402c8037066e016c6c2805702e20dfc0048149023a1b643cb86250c3a10f429d83b1033e0e2c1cb855f0a2e008a01bc17106fe1142016c03700722fcc743802d1dbd008e175802284af1f4c068830e813b178c014809d106900de01b8257003a002414580e501d212aa145c009026e091c41a805d04b31ecc255425782e200da0ffc7d905a900de01b8f2b006a3b6a0ebc03f1a3d06f6455809d813a08020dac72f114106ce00c800f10fa0074ad6805882a741bca6c902a827b4904b9b84768243198424483d6822b16142f585408227058c62640e38e5a1de4a5f40d38b7a0dc2040c05d01c5004e0ad81b509f100060898fa901a642ac0de85bd0102004c7a39083007a00042d68115100e04f408b832f20b904564148a6104e6136c56d4113837a0204000815281a700044d980010832034c139801d210606cc7d480131e8e000420085d50242571412c881c81a7004c7a381b31f5200ec00090a320e216dc38a89f121421b2419f8309099637bc3f480d3295a208c41588290016045408988392442235c43080030daa1b5c1b681fb040e55c42c186ab068221d443c863d10b60794818835505de0aba0d9c001136606cc357900e8367004c7a381b3007a420a0d9c0012146004c7a381b320e1054e0a9840083671da40d94013866e004a0dec0010831004e00989d9037a429a009c0012146004c85081d70962420a0ebc01321423ea400090a320e207fc85586ad0b6e1c540eb86d71d3e23b4021801d105a420c530840104e65ae20ffcfa90026428400090a30b7a0cd482e908303fe42442ea84151d3e02346e4837083af16dc38a949f09d102fe01f88fa810300044d9401380020cec00985bb003a00244d9840100ba56244e983db084620d2009d083067642ac7d481270002428c26382a92a3209cc63a8adb0592207446d80430bae27cc173400184ae020402a800100265c24030c4e51cea14a4a5380610ae1015600980811e8e0d3c838805507de12a2000c0bf05163d1c1a7801303ae429c146900f20e20cac00040bf869e004c05f90ab053a018c28c428b85160d3c0098063066e118485585198e5e16f4bb64461866e02fe84190a5099a02fa1f7c4e52dfd0d3e040828b078e095a16cc72f06960b64716834f0c110f1e2ea84e5294e0fbc00d92430b161b046b086f708d10a2e009970a84af004cb7f4081a142020485590830976095c05fc01318ea02fa12bc0812156004c85090830976075c8538e9f0d5a5bfc2df85b5006617541e38370815f1cbc1a585d50ba65b0a040c0132e160fccb7f401382e23d1c04090a7002601140de827308c202ba009c01302e25c22009c9d900263d1a10fc5d52b61075e2f2907103ae06f62f2821f1e8e5c24b67805d04ae42ac8388013045e0114041828b037a403a12bc5e5043e3d1cb8496cf00ba41c4009822f008a0ccc041828b0002403a10fc5e52e1205c420c41bda1061dcc0d9c32b20b904ee2df85d506e1020609a8081214204ec85594ff210504ee841872f02c61824139829103790206040811f8b7a0d2c39785d10ba61dbca5f4081a0e2007484190ab09a6020414885bf2a52273401787710359020684190ab09a616d4838801d007a3ea40408273296a2b6c076905d0946175c362849909f62074ae240819f52420c0d990aa8027420c853841321465c2c0098fa92106429c20990a30ca612f485094cb2d9d004e7d4908314c220ac4428013238242aa009cfa921065b3c02e85e1052a020c009813b0e8e428202ac001201e417408b813504e6015414e8fa900c6175c84185b9295a16b42698519215501560008081201d000682e811704e609241a1800105363a7cab08063043e21741b6870d2e8d000682e824904e6148414a8fa90686045c09a908314c2208c415882f021e488402a811f0626424485085812a0e095c2d680008a43417414890a70a420ce485545218ee6420a28bd73d249a0d4a282c513213110163bb876b0cae191c00486e10b461014b6743ed8ed60fb227dc5bb06e113de3338c3e89eb1c4422d8ba489e70dfc34c828689e303b45f44177829205da26dc05b06ea041499444d58c12159c1b844af9a5a57046998cfb02b20da46128b4904161f2c2578d232bfa1c2c382926119ce02dc124828f019a5a9c5da81832eaa20844388795103112be5a48d330a0a411c67d44a78b2216241b8449f893e055224ed21f08091246234840506e104be097961686e73fb4166905084f70b3468f42278b76354a017c5bf044e00bc3ec827b0f361b7c69f427b805e1f6413d89f70ac509ee2df827b005e556c3ec849d0dee09ec022808300ae15bc0a9858d005e0034076955b0fb21274b888491094e0dcc518449d85ca1a8a248c02f001a09ec02280ed19fa556c0b884fd02a616342df8771075a2734035971104960a8e9128a8f0b420d8c6648ccf164e22c466a427b834e00be38685bf044e07f430285d5003a0a8c13d801302961a240bd8a890e5e126459d90ab2142420c74f8f470b6a) (ReplayFast.packedGroup 6 0x31a463f81af00f61f0c00e8b13041a101c284857b119221ecab8820918b506be1088149003a2c4c106815b02f2491463484fd0a2201acaf38c7d080e230c3ff80fd018e05745f08973035e3142104c9e713c6328462a41f19b4e142463441e78fa61b942f441af97c20e8462d8c7704ca31f41b481ae83c316446d140fb862e2f7c29e80fb25ea2f5a07dc1e10aae2f6c03d8bdf17ca4e1c45f880f117a219446088af003a2bc4104899f134608640f3813507162f543a0866f28de5ad49fc8309066a132c25f92871ce62f4c07d8bdc83cf082429e8cd283c318ec5ef853d03c219a45eb41e18746157a0e7c54f1942029c97541bba18e0af47a7418b803a079c0f886cf24a102ce0f08c0f055e06ec67c81cf05c2123c364801d0012062c02080791a160ebc1ca832f1a1a50646708741016606c40148513093e340c3688767263e5872170c1cf03c2303c157801d0012062c0208079065e05541e041cf83c2303c0a4801d03160abc1d581cf039a0cfc03c8041001202cc014813108f633e20e7cb310092073a157c1490d120784607818b003a00246a4888e849700740a48211001221a20f0c27303c206ec0c5824b0cc202e4516424b83c2062c00e8b3100e23a5c13980b882cb00240b241e18186062a0ddc01d166206ec0e7c2ef1a1106ee0c582e10495062e67c814904220eac1ca83af19c234343a0818b039e3c5416987eb030207cc9288d030da2303c00a81bb10de244c6808e731a160c2c2f8890511fe23d4432892706f2305433041bb8e823164435890706f64ddc185829f192e342c15782ff04ca4a020c5c3ab072a33e40a482110a7a062c73982651a02156428081e0831706ec29e83af1a1a0e5467087410756316467c81490422342c185890711fe21bc43285591a06062cb0e8913267247a49bb848f1a020a7c1848c9702aa056c8e3856d127605e4922807f008a00543308ab283ff2a040ff431797be122431d42af8e8a0abc16682d11df502f6a4482a280930d3418b8049001a1a849bf897d0d4a02f43ea941d069e2294531434f80020c5c350800d0aca0124929844b0166002410885a702ea0ce4703802906565cf4088974d069e0d468458f43211e402c1dd905a869f103c86382771e9d0d36533831780c628fa084c4d3021100ce019803f1d090c5618a8fb4827f192409f417582ae05d215fc00f077908c601f83be80eb07e403a422d803a00220cdc22d0335071e269851e82c71f4c1a640ef82b203ba08cc1f9023102e600e83c280eb07a403a4085862e0d6200ac055002a5d341a74015802a058c00e81c707ae1984244834e802b01540b1801d01da00240b881c7017245d400a806b09fa1444540886d0462213c3ec881107aa4894abf8c2927d60212118c05502c600740768171038e02e48ba801500d613f415182bf0b0e162c92484992afe4fac11842bf80aa00544368a81003a002412b80b9003a0a8c02a816301da05c40e39175002a01ac27e9727153654349248499259a55fc118d2250109015605c8015003a00242dd80550e521cc425a82bf05a9015605c8609094e0d440b18535003a06a402a8385241901563048651017249dc2ea84a706a21a6c6b085bb02c645d400a8171003a06a402a8231086e0e0424e405582e20074070805482c702e41328615003a00240b581630c8619341af83a907631784b6743a980b61afc06a416382d6058c00e83a900b600244b886570d7e2ebc30f43a9803a00244b891de82c7007405c9175075255fc0b143a981725c9c00e81a902e64cc415192cd01d6547c316845e838f02e48ba801529124d5c00e81710efe1e8cb938a9b03520a8c1d491df2662071c96643a9803a03b4af742d589365c4419487290c3d02e632a80b8857f0b840118a34817302e415f801d02c50afe28382df0c2609f205cc2e5003a03b40b880152d9e5c3c0fe86090bae3614af64015822602e400a801d04fa058e224834e817319542e28163001a02e433b82bf0de20d3a05cc1630282170432894bf05aa111400680090c860054369816b02e2058c03584fd0a26211c3cf80b90fba560413e84b9166e021216ac00d0012190c2e080150da619542e2816305aa128422783a901aa537c08182288753003435b843309ba1f741a781212e990b560b18ac6810b2fac6058c23010a2bf2114c4650a220fc200ac05b0b821e1400a872d07510056114878500b6020c2e083a90e4e099400a877c845319542e0805b04520b541d8872d0e4e0fb4aba84dd096a16ac1ec84452aea007457b8b3b2dd90f6600e84a30d5e016c1d5844f07b22cec4ec80a122150f6621b942b0eba053c13443b18cb6170402d83a8845308a42c9826f0b321aec53743a98d7e1baa1ced6d31e050cd619a8c3286db0f649c381db104a22fa1aac48d00010cd60008335001a121c61b433589122c0a177c48b00010b9e10c963e85ab03fcb9241b1818602cc40f82110362109c23942cb9b1e114214cc4891a1100960668ccb2efa179445e91ff004a0a62157cf250596414a151cb3b00010a2e4d38a5c82fb3e8c74284171f61014e031829c802b00540078ad300a65e6a008c0150022003c2554123801203b40d487e6823b07cc1f18a4c80ab070c2b74037808a1e62011c11d006e008c02a411d80c6007401b85110e5e008c3ec811d0cee))))) (q (q (q (ReplayFast.packedGroup 6 0x21418480ee81ff34d4ab8887123fe21e440980cd0592082c1da8aa1154a092417882f50f2a19ac1c98ce703f6060c153881903ca1c2c08d8d2302a203fc05282230fca23444298313294615fc31c842c81ff060c9548d2c81df07ec6734017ab5603fa002c00505c60ba416e810f002e1a1c077817f05925cf40a38d55021604bc11c95c5104e42243f0908c81df0b8c174839f05ba043c00b868705920cb40b880ef0986279409e8caf20563e8483581d720f504f6406824e802f094400e80090082138c05a89c7010603b430481fd00ae005caf682a302e2091a087c01d0012010409e80b5021d04f6020801d09e1001622380c105c60b24000813d0009043e02d84ab021d04f6000813d09c610041fc81711e8a3e94ae2909c827b07d4000951913665bfc20883c71d5612ec750400585c60ba40bf82dd05923e8c846902d2102001468f82391046466c09cc47d29b1043e29a805b13620d5c19f400585c6051c01f82e305d205fc164832d027a09cc1198823021e04e4147905b211e41ac8058343000904f609e8031007e3a6427e803f005600742718009028a05b405a83e3095626d402d92e715be307a09ec03f027205c48434139806200fc74c412f85923ecc7c78b631f4504762078ad4803f017400f41138e9a1d2c47c886c81c7180c39580d2817b49b48ce87d902c2222420f4081830e062202fc26900be04f203ac01d054501961d180bd023a019433b87c680cb08641e787a3023a01d408980bd073e038cb1d865d0c320204a8692cd2a7a13ec03f8835149a039403283372d19047608980bd1366007410c800901da06a41e787a30f4a004c097811d08ed04bea6492270ae9044e1cf94892e4d02f600e80bc81c716ec20c4075844e54f49ab87dd0d864d5c3ee87d7044e05ec10c8af5244e47ac19b8c5f109500de1bf8418800700f440580030eda13240059061025e202c00184d3007a1db40059069046e04e408884bd06f220b409a807520be044c00a8e2d0e8e038c29480371c460e14530821d09b2548480f40e3a1c20ff48694075822604440da86b929d638b403a84e70d5e038c7dd90e12a421c62071c5270a5205cc2b782fd0b3e161c07141b5822643740da86af1f7106d6a9090ca825f202c00184d3007a1db40059069046e04e408884bd09920de414481b521b204bcab2830c825f3abc20b812f21b906d6416803d10161db400184c90272044411b800b09a641a419c90610e8e06d416c81d4836b202c001803d02720444269876d001641a4264823706f212f414486b91c5a149c830874729d6139c199828503690a2686f8eb121b61d1c1ff90d2850b1cbc2de860b24bd07561428a611d1104be0d382e080170cbc11b803d101604e40058003097a134c1bc882d0ff204d414481d505620054864812f0b9a4584a8e91c906e61b6c0208377803a18fa097c4d303aa005486483a706ee4724269801521920b3416496ad0d8a00741d48529025e3c9c44b897e875300548648799008245c21d3d6ad03aa134ca8e939112f63ba429480410f310ac640580030512134c7da882d1016000c2698a6105623aaa144c80b00060a240eac13503a90a264058003026a4894144880b0006134c25484e51abd0a2611b880b00060a2409a96ad008a0074b9e81730a521082144c135244908de01e880b0006134c3b6882d026a09cc530823705120e9c834922509a612a4272832b1ff20ff47f143a7867220b41398a61074e202c00184bd1f550e9e1448237105a09cc530803d101604e4088876d0e8e0cbc1c2cfbd07fa3eda1c0c173012e0932144c82d04e629844058003099200f43b6813505123eb2199c3331aa23aca199c3ff082e4352186ceaf082e437211bc80b06f2000c264882d04e6298411b801d05223eb4004806309a63ed444e8fae846f00f4405876d06f2000c26984bd105a09cc53080630a1a08dc18683ff0aee134c199832b20d10cce1f9889d0666434a186c5771d5622741998eb08513288c9594237846e41a47f686c5061a0a2211bc3f30696256c2c885930b2e0e9c11b4379899e000a1b6c063045a0db42fb87850f3d0db627d86df07c108d60468234839f073c1b68c10839f073c1d08b6e86db30940e78b6f186200741d78c390a96112497a41cf86da30b46128c3109fe0e146028c2506da30b461884ff003a2c044df89bb039e30e41d18378839f081444991fd039d0db61b68c39186230941c0850b03ce0cd21c0c36d187230c41d1838086db30c400e8b0106da26ec10289bf112622fc40781cf180a0e161c58381984a0de62a6925718210db6618850918490b4e0a482d286bf153c1b64359803a1122152c2070a860a921a7c983003a25542448000869b1bec363431789ba1baa186c4e51b1a529a170c5bd076e0b8211bc2371d150c2e0de845085ff0e2c23342e18e5e1e7c18642bd8baa13ea157c5d309f5082633396d083e31324a8094bc835f1d041e4414d803a101c63b81af18de31a427f814d03e20e8403d41f183e231fc63483a3035e31bc63b84ff029907c663b9387119221ecab88c5b035e31bc63484ff041106be63b82af00f631a40f881ae855f0abc63b41f183e20af462d82e118fa142c94242e18a221a5a15ec3a3035d07c62a681af0e161bfc6288c7d03e20e8c62d41f186ca07c2157c3af035f) (ReplayFast.packedGroup 6 0x8dc01b93c909d6148c2f0806301aa25f419583390d8d014e02982378cee08dc01b85bb0d36124415e86170e0e0a2c8bf81a6846f08dc92081a6846f00dc33d80e727d613b41f4917f06ba4d3c9f4832301a908c614a82df1ab9088e3d687a10d2908867468294843b09f414d81a7089103de01780f684132f9c5f78bed088202da103c085090e01ba102c5f711f20c8448e41fb803601e43da8a21057d07162ca81c50abd060e00e83dd01da07f4165407d830601f47e741e581da12620edc7130669075eb12869083ab1d941a341b5997e06be2f585ef06690696527881a832f0a7419a418ba43e0c5a0c3c76105e500460088cfe830b0ae425595bf015e05ea0c1d7451e5a132c7eb4153973e119a0a8cf4d202a430c1dd906280d30074004800f0032006c03c8af500d103fe3e980fe827b08c411c412facde5b2c27b408b8cce0334246808a823f33341b18cf482370074b8f831d08ed043eb8e8f2a820f02546c840af823e02ba07ec20b040e2bba07cc571028a067a067c80d0ea1032e255868881930dd407b40a5814a175c064800d001213cc27d40c9814a1f5435180630f0228da052c00d0012018c06480a5050e1f5435186e7002a5bfa052c0c9014a1f54031800d0d3219d41d7834b034e06a40768041017205cc210839b0eb5032606489b31cbe1002064c37f1b5d02a68ee8238814b194400680090faa1a8c3398675014a1b8c06940a58faa1a8c8d88063071e00340d3845103525192043c6410a2501be04383af00dd021ea9e8cf9168e041c6728d310e3a21c4432887910021d0403780850f9e082c1088149010e39cc6678d2109165b7437c8d11106e199c05b80eb014a0dec14f8307285502960a482110e82082c0ed8181273a08040518d19075614f49aa8c66810f0214943815906125a9ca36806b03b6122c07e406f9766041c672953d19f202145a3930910e221940878d3128de4e1414f887910261d0443988e911361f3c105870d00de14f42af96e9290a49f491692050a2a029431588092936021c4738459086e466c0a9406faa7a33e45a3810719ca2ecc042930910e221940878d31270a0a7c1d9812f059221e4409946f0e8220040c1820b15322a74054811b0d920ce4216862b0fea069408b848b0f9e523c9a280f90192032c155806f278d021e04287cf076a2d1c54c8a9d010d02a60c18135066e08840d24087815234443328d39019e44ac3bd80870d62172208dd30910e22194a3783090e8221cc474887910261f3c105811b2dd249f4916920520ee0294404412f968e082c04286290546122c9668209016d046e692833f04765da46118363250e333a087d53d19f202140838ce5168e2ecc0c187cf00121b941d68c67159e29c469c853d1a22043cbc0862904ae20fc34180b6821f021439e94251a364fc405b4107820e0e4c633410785922d1ca9e8cf918ce021424587cf072a2ecc3d396dd0a7a3444987839707ed03fe4fb87350b9e095c81340ef830a033413f4085820e34d40cb839f02a22ed40838d351a5a153c0878d33010a073c077836719f604bc8bb40ef820e34d4077813d0592065a077c10f1a66041c69a87bf02a22ed467d80ff01de5ba46738393032d03be0838d3501fe05445da8cfb010a073c0878d3306d21efc00e8b49040a029c63480ef2ae221cc474887110ca21e4409874103f606bc9c2927d290a4814abd885723a903fe0a880ff1769041e0878d33010a073c0a88bb5003a2d241d18cfb0f960da439f88791002041c1d6814d014e29c4781853d0235043e0878cfb030e04bc0878cfb1a5a00745a48151176a0d7c09ec39f18d1043e6968151176a04f469a810f0ddd04f600e8d2d1692079c691848914490216696818b19f61f4400e8b492eaa21e446280851a6a04f40f381d51a45062e0c380859a5a05445da801d169202140c5814c827b021409e819782a22ed40a6801d169234b40c5c12f06bd04f66998151176a00745a48085029a029c10289db1a6a0e8c67d87cb2eaa21e44628813100234b40c593af1a52344c3a7813d0a7a4c7421f8181032e09340d2813524a104f6696801d169205445da8205025e125a042c08519f604f40c3c3a31a6904f60428cfb025e05445da801d16922a845528d2d071a04f46734085803a2d240c38085036a348c0f38d350f8a075c43c975483af079c69a88c502a22ed4696812f270d06d600e8b491a5a1f440da8879118a07562819462836b0074baa8b48830f061c691801d169234b42818692830f061c0f38d2d1a6a05445da810f0f51062e0c58d2c830f34cc0c388791a661f2c4628d2d02a22ed4097850f16a1062e462801d169205445da84890549062604b82ea830f054439f8bb482a300745a483a119f6082c1d78d350f8a34b409781510a7a125c464887b271905460a883a119f5054669687d1029200745a483af025e05440c38d291a263c5406780a32685061e1d78d2d0fa2052400e8b4913b605446948f15014635240db934501d602da0a8cd35003a2d24106946b119221ec90a413d86be4bba097c10f1a59021600e8084823734b400e80a3176a2d241e693af1a52344c3a7931d087e50240c5410f803a12245a4410783060e5c67340ff8a9e34b2077c39319cd02161d58bb5078a34cc25795c106ca041c0ac8b49016e0eb469a80ff24d2)) (q (ReplayFast.packedGroup 6 0x2419c886d15020004203809d022221640628559072a119c1958133094a2a6c6d0838304ee2b8a062cce9018a0662044c01d00d602dc042806f01121202084c0ad0f121abc01e81ad020e0244084800102d605cc19b801d00120a8c9f5840708a206f4548824d07062b8c088833904ee3682048c03d003a024405680452b66042611d81ac820f00e407940ad807203cc05640c5803a025c3dc97b2815b0ce419b8107015a3d0483e906b003a00240d6803d01221e2c12640ad807a0074083809101460cdc0d6973d007205ac27e80450d5e0424436806f054602143e6823b065603140a883af02ba4dcc0d580c70159042601e83372e7a02643578d71069d041e19b81ad2e7a1abc01e8099008a007400480790436115c042862909fa05546b880b70cce041c1a78f4120ee3c0c0d18bc3176e1a345ce4107810a18a40378711040e4dc204cc1ad007200f40b98337008a1abca44946126ae1f5c11d83a106560ce408380990212045600e809101890426b9e82a102a20d4408a8bf0820f00f40b9816b035a08ec357801d2912055417f82a306720cac1d093570fae1e9403c8337008a0024083809d106a11c46a780df29965c9c2284107820e11140848407000102660d693570f4200f40b9946100f2011400e80090a72026442f8512835b007411096cf007300f402282910b7e556c01c80af0c120dc433a801d2e3e07fa01cc291007100f601e83370d5e0ce4259802f0e6d00f6357832b24d20ce419b92b3007a0a442df955b0c1200144e682c905ae0b943438a87035a41ac8158b6320f500f652492b306a2071401e8f4b08263d3a0e2c1c51e9e405c85c90c70ed241920e2c41313123d2a0a8c151217d02e604693c9052900fe01f8761099a02e20ddc33d02f5029605280f28363056400696a6835300dc8d841658e26071a0a9c11306b6219c5b941418fa622dc1ad81132baa114c4a440bb817633da096c1bb2e190486912834e81eb1c44b658ba70d224b4418840ed974a2bb45e2820b03ad02e644a88fa80b34cccb61402ba38e27a4096856e801b00041d5800d00aa1fec33b812100b211dc26f802a80b302c400083ab001a01543fd80e500ae07cc05c82110852016483a81210cee002401b80ed1a3a128428e8451044a2a3c07a827c805702e410883ab00aa10a402c907502d6000400687fb0cee00dc343815d08ee15acb8f878d0442054c0158fa120f609ec815405980020eac00680550ff619dc108814901720854004814104f229349dd8059106a22ec21d87b6828301541d5800d000202e410a8121028212246b887fc828301541d580b9042a04846b88720823f047c1b38369198102e63ec800d001200dc05c80630d0a1a7205cc3ab01720034004803700462af2090c3ab072a015408dc00d000203cc3fd93e904a104267898da115c60cac1c18b6920ce3c04167902881c31f541c740b3881e000202ac0f305920034004803700c6556c0d480b30046129c02a805b0f02175c936808301c61694021808185923c4c4d48979287e042416240558166008c164955b00aa00dc22880e1028219dc031800d2e3e010c00082790236137c2ea8081043204820a0c0370166114402a82c92ab6038421b867708ae03d417d81ee81eb05ac046846d09d60712070c03700c6115c228800100463584253800d01da06a4004871b0de22cfc22187e706d2155c21a88a12bde35c40f140b380c6025616480b880ab0b24123805500c602e202ac2c9048e010400695ad049201e40248009006e02543ea80551a2e2f1c2b781b1112e4c4a04ac2c9048e010400695ad049252240248037012a05942b780910282031416180e1039a492c6be800127ca1ef406380a300d6151424480f50165059616482470082003400481b1112e0b2401b804926250256a44824700820b240068009006e19cc0b281b12812225c1d980950c4d0596164824700820034ad6824900f201240b581730ade024406281cd0282093c0b24141859200dc0a09313102a0a52127c0371835092616480b9048f0b2401b80f32ab61f8a11bc3fd0e9107fe11b81ff000a008a11bc0f3001a522400084350de22cfc1b49589151d004e0b8816d002508c6000827d06b108a6082825084472be497a8afe84430114b5c41d1806e1a8a0cac7410c5d05569f582a28283018c9e6929a81e700dc35040cb803a002433b956708ee03a406540d5a7920fd42ee91de816300dc15b4055806e018c6d940538e224dc201bc0370caa015402996ce80ab193403186990d36124402a87ab00c61a64326800d0012069c4f0846b063d02ae3b5859c80a719540298e8d034e003401b805301aa02c4ac480151d1a0174a448651047e002442c856f01c20264ac0974104521e7c0248bb909ca05c427e86290446113c055853d0002074459f84351672495c7349225073a03cc5a340d580a600dc00a95890441014e0298037002a035403193c90d5e05043278645143608c20a0c03700a6005406a85e12b624f2400680090c9a190c50d94d11aba03ac9f481410701035601b8053002a018c06a8294828306542b7401f861e13ac00f40d58cee00dc029801500c6050406a84e50a250356195805327d6011401b801500c6003402e816b0cee00240b9809d00425ecc4be87c70ca2055432a819880a708dc031829b00a6) (q (ReplayFast.packedGroup 6 0x3a340088015006e000417e80530b1217042e18227005605c4225844508ea0cfcb018059823a318a029c0370cba58ec53e402b80220054b67802d05324f2427580372e4e56c4291827315360a740b88051257605742b783f7038601fc1ae802b0335014601b9508805b004400a803715365c9c00e87c900be106200ec0372d9e49041184015803a004401b849b2d9e191c32b801505324f2415c803700ea187c14c80672792286c1b3401d802a1f4c00e82990cae191c10980ab05c9007600a8011006e0c1c08985e5075e18a43c480ff04ae13f432f80750d060e8c00e8313029a0bf4b668192803b0e8c00a8011006e0c1c089825700ea1a0c3c480ff0cbe13f42f283af0c5200b400e848700a5007601b8629003a122c16b809d04ee1a3a00ec0370c521a4400e88e304ee4cf4400809d07ca325a016c3a3002a004401b83070226095c03a86830f1203fc27e86470bca0ebc314802d1a122f14659814301fa029c0669415072e33ba016c03700ea0044314802d261e014407a848908f1014602896cb24ae12242a1809880a332640de8d050266150c077402d806e0b040168051010a153494289cf206d014664c9047015900b65d3904708f1005600880370f120054068802d179a0b5407f402d8dba1dac1888322802b00dc3048419002a5c22008c06900a200b4008806507260324149829902e20abc15e836d00b20cfa034c051006e01a40168011006e196432581dd02460ec41274123805a004401b86590c96016c0ee80510b2609c416f810395d65b3a028c051019209843248659049e0c6c1a840c9805a004403280370c12017e00a8ecf053501468ef928b00bd00b616d85c30476090c0168051064a05848ef805f8e12093a028c02d006e170c121823b05b62eac03a8649259a0d440b0831905960a9a016c23b05b600b401b8075259a017a016c0370476170c008800909aa08c2008c0370022196403a8065002a00041ac802d05b6090c966802f043a2bdc02f843b04ce0584127402f8a3600ba016c03701923b3a008c065006e01d432486590476004414c8343053a05c4000802d088a081c148973c805b11d4081975108e2286ca684011806e192412486a906da17dc11d865900ea09cc3868065059248d4174802d00220a4c0b8833f27be4894091812a802300dc03a82df259a0ba432c864904a200440e5825f169610ec02841cb9aba5bfa091d4a10dae23ac7d1406580ca19244d980090832048c1b6807f00f227dc01b8075040a0b3a008c23d002101961b2803700ca182401b81cb04610a6e1ac8000839700dc034d17f00ea50ac02f40658cb2019414c82bd00d200dc6ca8373053501961b280370cb601943ef82bf053650ac1b887ad2c5e08ec0e54371806e196c03287df06ca0afc23b80e981d20dc215fc6491d1a4f2403385e1057e0d9c229824e86e70a9c1b8ca4d01ca0bc21b3c6832ce10d9620c803709f60fac304435f9ab20c021add6cb0331048e2dd80370a0e07f403a8123054d054e3408152824707cc526812315e90a6e01b8074840b05141024299852a002414d4291852a16acb67419f833e14a433841bd853204ca07cc2fd0001033e2b8816f02d205242288457037a14b407c4063808e0d6c0318171034e175c0b484a7028a27cc2eb8063065a0c7414892cf2e6e033a1adc06302e2069c0b781490e6217e439d881726521e5c05e4357859219f2116c2f71401041e105810682a708b42ef4141845a054a076c22d0281007600e80ec840b08b410241e5803a07921a8c22d14dd088e00e8222840f00741034155803a055210ec01d043903f600e80fc834b08b40d24051845a01420c2c22d03090936116824c80df007403740e3845a038a07fc22d01fd044e11681128697007459f4257845a095a12cc22d04b1048e00e8122868f08b421c4343845a284a199c01d09e90c8e00e8404863f007444b431d803a54ba143c22d050d084e1168212862f007443b4313803a2132188c22d08390c36116835a860f08b43c142ff845a247217ec01d080d0bd611687b6845708b4115419d803a0672179c22d13d50bc611684aa85cb08b45b940d1845a0342171c01d0905037e11680de85c308b44f642d9803a151216bc01d09290b3e116899c859708b42f142bf845a20ea15cc22d16cd0ade00e8d4e8563007436742ab803a0f5a06bc01d01ad0a9e1168a88854b00745e142a3845a1c3a150c01d1b210a46116855c851308b440f4285845a151a13fc01d0ff509ee00e88a484f30074378406d845a01b209bc22d026d09de00e845a84d308b41ed424f845a2962124c22d11f101de1168076848f08b45134225803a5022110c01d27a9086e00e8b16805308b40144215803a2bca0f7c01d1629078e11685a283af007457341c5803a2c8a0dfc01d163106b600e8b1e835700745ac41a3803a2bf20ccc01d1659054600e8b42828700745ab4133803a2cca090c01d15fd042600e8b1c820f007457640c5803a2d72056c01d164102a600e8b2e813b00745984099803a2d4a048c2cd01520e42022d06b1f460a0474c403da33a050a01cc0a50ea500260048107007a026401c83370d5e007415180011ae2144c19c81bf2d9e5d34a658120801306b411d801d035a041c01e86af02aa0a8c2888109012202b404c8079007205ac0b98337008a) (ReplayFast.packedGroup 6 0x3aa484680db218a02bc06e80231f660a0415440239ea2006c06d90c5015e43248468b690656419a00dc01b004642ea00dc00d003609cc0048fb3211a3d44264907b0eae09d430490190a6a54641648264803700247d9908d1ea2006c85d84c90551006e84680091f6616e47a88db71056221400d4023801a006c443882d1ea242340048fb30b72008c05790c920f657143f484d904e640640948b0d096e0202011c0091f663d44862879320f5006e8468f512382432405780b3218900360068009004602c40d392c301e5003600681a7001a02940118039016200dc00d82c91e2626cc02684a70bae00b452d826f0e720064162816f2b7d013601c80a5006e50fc3f1800d004602c476781db2af100b601b803900363c4c1648023094e00b400c8263058500b600d80370072008c4d484a7016200341648c3b1e264ca40c292370b5248f44b2943707fe0b44783401b81e60134011801b007200dc1c982eb001a029405884a700c64ca41598039005a0bc41828a7880c7006413182c6803700dc01c804d05d60a7c1d58393075a0e7c00680a5004602c48bf836100d20a5c33082ab019612240318ecf023e35848ce979b020a006caf681350ae20d3c0c0927280d30034058917f2df901360068023016201348bf948911765bf2026d4890162003401181b11366029403483a5009a176c04340698a261c2c507400d8156003202ac6f51b3d0036058868b014a008c05e8171001a477c02a95ed1ac203ca02ac0b1001a477c05e8171291201540528023117641ac7a0907d2b8a3e82006c0b1017a05c4a4480550d160294011805b0d7e003429a917f019a3192006c0bd00aa053c08d80b1014a05c419f81730d1600340948023007200dc175806905ee15bc04d819f254e0c9c2894069807202c401b87ed00d102f605e822901e50336af688ba817b52248ef80bd019a2bea069c40d0001033601180b1195d02f6a448055001a008c01c80b1006e41d44e282970cc222ec15583ad05d60e4c244829f00c502960118039016200dc07984a701a602bc2ea85d70ba6041405280bd02520154a4491df27ee367c63888bb20e902f601180f301a6175c0d340a581e602bc00481ba80c72ad490586ec809b00dc07040238fb2008c06682a30047013403180b1000209e433c87ad0072008c2fc80bd01ed018e3ec81d0809b1f640d440498baa129c07140398092000401c80b101ea07fc01c80b107ba03cc0578400809300e405880410106015c0264039816200e40d392412dfd00e633c955f2912029405888e511b24b3c0f6806305ba0124adf803903c20b12031c03701e6018c08240f580aa09fa077c08310820c02076c2450476090205dc01f0d2e100473189b280a7007c66b403d810a0f44037401f803e0eb407c84fd01de0ebc1d1802b075a0e5c00886e52a7e00f407d80530cee09fc0004053829a0bf407a8075259a03f201ec3ad0cbe1ec41d7807b074600ac1c481d9029a0bf42f2966f2256316200fc0bb075a0e5c1d780110dca00f418683e7003e5b1c02980ed1e2603d694f81552cc903b61d683af00221b943e980d9071e5c0cb56922480a7004419b828d00ea48949f5966500a6035c15094a72acd014e1c18ae309a6368200fc0bb007a1b940898011075e11a4b7c801f00a603d419b96f90dca03b491240f5875a0e5c008923708a1014e37287430281007e05d803d0dca044c3e9830f0dfa11a4008830d2df20a14aea81d507ce007c029886701e9007e00f838681eb02ec01e86e5022611a400881d507ce014c38f8237148d014e1d683970532533c5aa8074807b0eb41cb83a3075e13f400886e50fa6079c13280a500ea0e3c029803d01ea1ca40fe8b0d094a0b0428b85951f32489406c8f1281eb1f4c00886e5071e058c13e853d039e0d6407a82231962082205dc0a5075e0e8c1d684fd00221b943e9838f017503f62f7812f032503d60908c2f180622445f740bb810a01bc07a81df1742066405d92fc81eb0bf462b40ef850e382a032ca4d00c903a6020811481cf00dc24d40e582920a2202fc58900bd034601b8506819b00dc34f40c983d20462055c0371019029e01b8348813b004467440998c120c5a034c26b04d901960ba82f480bf16641a340599e02061c787405381ce2d52026c3dd24b100b60a5804c805709dc3888107066500762458487013900564f287150215004e0cc848d19f100460088037002a5c9c00983290b76130450f84fb00ea007402996df03f209a4707401d802a004401b801300ea0ca454d85bb01d20a9a009c01d2d9e004401b80152e4e01d401585c12a1a4b34b8480091cc6532401682652d1a004a016c01d002200dc00a802b0b8258ec29884dd00ea2934029402b80025c2400e87370022005401b96cf2e4e05c4a659225040d0076b678011002a00dcb93802b03e607acaeb80e50aea03ac421801d04e60a6421583410e161064291802d0efa1f7c1e2818f00020bf402c974d2e120dac004817110c6124c91282e1110a010410b8ad480b3004401b96cf00560054b9395d701d607ac0f98575003a0a64215870b031e000417e80e5108607e455782e12e9a0a7402087ba805b00ac0088037002a5c9cb6795d701d6007411385c3053207ac0f9842b01ca210c2ba800105fa0b84020805880571064b67802d0532)))) (q (q (ReplayFast.packedGroup 6 0xa6bac8051067d00860078085065e0084008801a8043000c02380350c5218c4a26944b12f250fc0b289a8801f000c01a82c901ce3c4c0078dad00061142007c00b015e00d4023833e800700bc00780030126028c0058047006a0b2401480eb27d61a0c22f84770a22056c29181b7063e013c253803b004214ca027c15b036e0c7c15684eb061e1444aa082e7072e024201dc29f0b120aec253829d018a30045b58c2327463082014c2c90022006c00780850c62000c00584fd295e0e5c06d400f8006002c02382c900525cf491283770042003ca53803a8053000c0058047059202bc01084b90052139401dc2fb005d00a600182c929d60adc1d781ec8043000c1bb80412e11000e0058003015e0b240088035155a011c00d80a7004212f426781070fde03240e69709044a05cc22e4021806a00440058003015e5bcc556801b010a18c401484fd0592011407483af01b5000e02382c90022006c0538035155a0c548e0888700160084b798003034203a4014c4172bc100860088035062a011c008801b014e00d455684d30b62051c0058085007618c406b91c1110e20b443f889f233600c4017851304e6116426b87e9009e3e3c7cf8fab29b25ab421b8fa680170b240058011003600d40478041036600840148093155a16c4023814714da029c26483df10fe466c03b809504e60aa47c78fa708260feca6c96f30fe6116491e40218042039415b40a7806a043a047c17b008f0b24053814901b2011c13d8221011e10244d940a7820a002a01dc0850c621092011c03b0046006c00580af289a02cc4d4403b8672008e01180358012001a011d43f00460cb400d89790e1a26a408981c70c620212011c33f1e26002c164816902de05c42e58957004611a40be400b802200d408a801b288a50fc2d789a9098e2a140058219014e0f7c44188d72936042c5e88de7021a53b2005c115006a50fca22801b007604544d48a85006a50fca2284c7003616bc08b82c907be221c44188d72936042c5e8832d076625e40d0800a819b03341a54117802204544d48011003600d408a943f0b5e51143af84c7150a0f7c44188d70daa0044053c01b022a00d4a1f944500771c54a25403586760454053801112f2006c197810b022e00ec76d8035135216c426494e480770454053801112f2006c197810b022e00ec00d85b303e226a2053c115288a029c5344115866e0b2408a955b02f504560048ea2822725e426989a882173e7c1688f00820f3eac1669032820b05c400340dda8de49f418496a28033003c00c8079048d0116966802e803f03c42ec848d1885001eb8489b3000e02bc02280dd003e5cf206ed6ff008a04ec07b800081af1c340e3404581ae0b24000801100365c244d996ff03ea001c05785b3027a20ac44280dd082201147a1908f11fa02fc8428523052503767558e8123823a6206bd70900020384017801113662b3400380af2b7e094a00fc0010022037407a89b32dfe0414070801f1522111c90e84110705007e2df80e3005e08fc09d801f0baa004422880d70a225d4206bc21f0f5a11bc0dc80d7294e08aa082c5bf01ba5bfc3b180e28203038400040ff817e000207ec48b090e06aa077c1af01e5003600680ee81f700341af403d801a00f2044c00d011103e6006818281ef003410340f5801a0552042c00d010901be006806e81e700340e740f1801a0532076c00d0379038e00695b48133003404c40e1801a0bf206ec00d0a35036e006819c819f003408040cd801a0b8a065c00d1681031600686e8817f00341ac40bd801a07f2058c00d161902b600682a48157003440140a5801a5a1a04dc00d0601024600687de810f003464c4081801a32e203ac00d018901ce00680ac80d300346454063801a32ca030c00d172901660068c82809b00346a6404b801a337201fc00d142100e60068a0c806f003465d40339d9e065a018c00d0c1100be0068074805b16c48e688fa800f02bc008802d000e07d2016c0110796114400883cb009600b41989207005e1ca43988621049202bc2fb96ff114e115c030834d05e6033a017c13b2dfd00b6076800d047600ba003c00102e2001c7558411211d008e003802d1d56008c847402d815e5c22003c01b005a001c84487611d3200c42d78091205a0c7422b4007803600b474c80331e0a472441587f70fe208bc4d4800101e2476c003804500e500ce018801b0b5e0724223800101b24204164860f04723454411919b063a04e4816402d805a00cc0e4800101b20b24a8c84bb2dfe5c2420880611d4100ce016801b006612ec01c803f00463a8401b8e9c807f22d400040399e1639f41ff8b0500c23c1a01bc12707de1492019c01b045e0aa4a8c8c3b0502512a016c22f0066006c2d7802d006e0f7ca8c845511060b24168843111ae48dc1be8058805b00b401bc4cd00463a92016c00d045e00cc00d8085005a00dca8c831d0fdd00de05f80270ec2546444186a9059222e492680d90a2a06842aa402d845e00cc00d802d004e00fc356831d206500b600d90af1d4a5464318839920ed006e0168ea9003605c485d908d003600dc19d90c8806f41ec01c9019098e00dc1e98fb28073006c0168ea90086016c2098083051e431201bc02d00123aa2016d08d00471044000401b80363aa401190bb08360002011d07b0036) (q (ReplayFast.packedGroup 6 0xeac1d6801108ae114400080510abd005600680ff002a00442fb80210e4a02bc39586e500da293431080370002114404d824b0abe04dc8be403780221132010c22f001a03fc147801500221c3400185e502fe08cc4148861006e00e426289f70042546404286f5040641ac00780f7197e0dba01cc011009e000c006822f02fe08cc4148861104620bc19f85fd0bee1c34147807900fe179427e8511095200ec05c81a52a320214037906b06de00f4107840b05b243e42439023197e095201bc33f00fe0a3c2fe8011000600dc28880b90002026c07093eb00be559c37984471b3d00de0018a4d13ee00841088001013603848be83ad0abd008673980650172559c0174015845e003407f8003002200040708037067e05fc00a816b02e600841268023822204c40114015845e000c9598485002a013201bc0af0b7a293407d4023a44a007a006c00d007208bc1398047005e04a40228057042205cc011803108be28ac04e402380ae05cc0f4804700b609cc0418037045e00e4008800d0d7e04a402280430d1654940308c07204a330c01184ef0146155c293830f012209942e386ca80af011c02d8273010600dc11780390022003401786bf0252011417b80430d16016402b816b02b601869e4909880b300c4739845e80af05e427e820104e6000c11780590a22018414180a700ae57340cf4061a0d641e420780ce80b34f243ba822f00ae0a0c6324057ad325c32022c27300224cc42c881f6807300440238273006e0074001800d045e0bac00d8057007209940229494807303c401c903920f23c441b488f712ce07ba02bc27305d614d41328030808f000c006822f15b6004402382eb01c1011e2b48adb08a2027c0fb93eb013500e613980ca806f09cc1cf80032a7a026200fc22f028e000c11c92231aa90036006827307ba2a3a006c273085e09cc11784a312ee010427180310b1a128402b80bd0d16000c000809b001a10dc1538447095a16f41a99518801f00dc0078081010e00e41c9801e8073003c04083ad010d007e001801e806f003c0408c96801f003c01c80c70006310c02383ad006d011e0078039018e011c5c98003188655c443988e9016e065403040478006003c01c80c70756310a01cccb500b2011a01bc047196d003e007803700060ebc04a400f80720e4c01b800f0006176403d80bb2f5a311a01cc037000602ec00f40378006310c1d58b93035a003c01b957110e623a4438886510f2204c03880750006310c11d820b016e154401c8061872601a201cc74101b500de05d8cb6801f003c01c83ad006d00fe11d8763027e093201cc0030ebe003c0318393003f020400f8039193a00fc1d58b98807f00dc06b81c48073007c0348095019201cc01c803f03220182064c0810e2201a43a0807100ea032424680d9171e153c9c388bd117e08ec432880f11d2036e06e86c9245903669a5854b016d0326040871100d201c403a81d7090e08ec35940958756007e040807100ea003c62385d9003e021c1e892f5019213f429e807b049605da040d53d00060e8c023839f1885011e04a804680d301a464680c7191101a664480bb191e0204034821b073e0eac64297ad171902060018c3c808f011c65e40598746326c1d78b970102016406bccd9016d031e04a80c7075a003a063c35500b1025604a8059008e327401b850f07a102561cf83a3008e000c6234059808e071400183ad0bb1011e02380590006176202cc04700b20eac0eb4059808e0e7c0df854f012a4bd2023c059008e0eac0018c4480b3035c02380590a1e5df4464887b242a0eac043c003187d016604381490422083403880750a1e331c02c8159234201ac0ae80c728d2122495a40d78742011e0238b9701ae018424687c30a1e17aca3188c311be2ffc1cf807a81af01845c780b70a160f42023c04701ae021c24486ee81af011c3af97ad1936143c2f593c12efd032600180f12f5a30fa023c003073e03242a780f1003e272c9078047117a22fc43288e901ae0e2c61e40d78a9e1f0c3a0867f24160ee4a378767139220f2064c08126b6311204ac48700e501c61398095073e01d4064800300e21762064c0031886000c07885d90192311403a85ed0062143c753977f217200240b886c902590326a9e8095812a06b41778063012b007403a80c900e612243ce8081017600dc37780612d96142404a40c9803a02dc06485092509032600e80b70192007405380b70292084473983550212121c22040c983ae122428496ca80eb000403a8214818b000c08040a988fe019c2f0828b045a09c2053c0030756026204ac085014e02542818150812b13f404a40a789fa0074053853d2695029e66d884505a6055c25040a38022115a04ac15b1089024e2818dc90151007600e8000811f07ac08682ca803b007407640778382020a03ac48b01e5005eb10801680531c34014404d81fa0134244807480a310dc04d404f8dca0c32023c5e70cc64bb201dc32f0ae5006600c82f0805317c40774023ad5a38b419f4021816a0c2a007c00301e1002eb6780af0249000e0108003008e00d400780110016044ca1f400b8022002c0578003006a26a405995788043000c0088022801f0b2401a8047004200a4001800f2e060e5c1ab400f806a0b2402380210052000c00d80850c62003cabc85eb1a6d) (ReplayFast.packedGroup 5 0xea008c1a3003a13f401e400f820a00e40128415007500260078105001a1cdc0088009048a038c2314011820a00e4069803a801f00d4006870d005e008419f800f017a051c91a89f1002604c492184990b1a05ec06883dd01f2028a007c33f004200bc3868737092614440a389f10952004a006c23b001a014400785f700c20a4c02380110296051408280651ad50046006800f00c205ec2888235009d003e00696b705320a74007805f0086015400885c700e20bc4022804105fd003611d83930756003414980730bfa005c6ad804e802f4a1c03480172d79003603c8073002200141d6828f001a17f405585f700c61c94395806d007e188401b855f0016057c046400582da059c00282f080c701ac2f2953d05920cfc031933300de02144f280f703a6022c049400daa7a52ac057800c80e70a6400885c72d6e01a46ad805880d30d1409f840280c30a3c0304017816a0304201400d89fa1444268806f01ee0034b658b5f00d1003e00b800e80e3040c007400380064a82022c045001d002e001800a80d30bb4044406582a6003a031c00300f9018607a800e80bf07ec0074059800624a202bc00302f901563ed800e80a7000c1814051af06003a027c00312c901360018fb0808f096c007404384ba003a020c2b5001d00ee0018fa28073000c7d6402f80063caa015c0031f5d00960018e848047000c7d0402180063ed200fc0031f1d00660018fa4802b000c7d3401380063eaa006c06f010a003403780ad010a004c92b854f004a102a006c02506b5000e0018006800b06340c44003800605c4021800509c61002002c0050022000c0b3816d02920ac403c825908a100160018043045e003400a80110252020c01880b100b605c419d89f7000a015200ac00302e205b40b3822f0032063404b801105d50036006800302e2010c2719098801b000c0b8816d02ce08bc00c8299031a04fc04b82eb0cb25b3c9e48a1b1ab9000e0018101075a003400f8015004207b4081400d875a003407f80150046007c117879f2d1a063c27085048047003c00f8015045e00841cf80c3001a01ac029832f00724a1c14a80792d1a59c400a8021045e01ac00680c3073e0044029801f072600e414a86df0b8e0cbc054858d008200bc23b808f01be13740c589530a5e395a00fc021002a0b74081822f067e00540088e230042030c1cf802b016a0034007801f0046093407980bf036a007200fc00f045e0eb419f8011002a388c010839f016a030c020800d00d61cdc4368511095200e403c824d0456044401d801e807300ac05f80a1007101161598299049a0c84116403981e600742bc82228043))) (q (ReplayFast.packedGroup 3 0xea002c0050bc24f24033800302960cb41c9847f238e0be40a28d6a800b08ec00180090ec60a6402e82bd0009000e11d8009001a00040528049001500060068001075a0eac004802100060274066400385d205fc16e802f0076051c01080010006007c26983df10fe466c003803b088e0054a6c83f908b2562400c4003859200ec010801b2e7a00ac00180270b0600b2006c04d016600ea004c009001a004419e814b020a003c01d803909c60fec00c40118012003400880bd016202bc2de81e30baa1002008c035001a002436f839f005e013400b801100ae00ec0f284bd0025004604285ef0021005e02680390826) (q (ReplayFast.packedGroup 1 0x13407781af005209f4767836300b6012c02c818f01a9000601a8009000600c4000814b020a014c19a80770065000e11d80050032000c082803907f6) (ReplayFast.packedGroup 0 0x18a000c1cf801d0002002401883390046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35983 : (runProg 6 (evenMask 217) (s35983,get4 s35983 0) p35983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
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
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h94 h98 h100 h102 h104 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R Z7295 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R Z4344 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1823 36),(R Z5251 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2694 u100 100),(R (R Z6390 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u76 Z184 76),Z3635,(R (R (R Z7523 u24 24) u88 88) u98 98),(R u76 Z184 76)⟩,⟨Z984,Z4630,Z984,Z984⟩,⟨Z2038,(R Z5436 u106 106),Z2038,Z2038⟩,⟨(R u127 Z2850 127),(R (R Z6734 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z380,Z3874,(R Z7742 u98 98),Z380⟩,⟨(R Z1177 u88 88),Z4781,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2244 36),(R Z5739 u112 112),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3051 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,⟨(R u94 Z1480 94),Z5082,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2515 49),Z6023,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3219 94),Z7166,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R Z7356 u98 98),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4426,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1839 36),(R Z5293 u106 106),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2743 113),(R Z6478 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3701,(R (R (R Z7546 u24 24) u88 88) u104 104),Z244⟩,⟨Z1025,(R Z4661 u106 106),Z1025,Z1025⟩,⟨Z2125,Z5486,Z2125,Z2125⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6800 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3931,(R Z7763 u98 98),(R u65 Z434 65)⟩,⟨(R u90 Z1271 90),Z4810,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2318,(R (R Z5839 u106 106) u112 112),Z2318,Z2318⟩,⟨Z3096,(R Z7020 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z671,Z4190,Z671,Z671⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5141 u106 106),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2538 113),(R Z6131 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7419,(R u65 Z62 65)⟩,⟨(R u90 Z905 90),Z4472,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1911,(R Z5320 u106 106),Z1911,Z1911⟩,⟨Z2781,(R Z6568 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z292 102),Z3760,(R (R Z7562 u24 24) u88 88),(R u102 Z292 102)⟩,⟨Z1071,Z4698,Z1071,Z1071⟩,⟨Z2147,Z5600,Z2147,Z2147⟩,⟨(R u113 Z2955 113),Z6850,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4002,Z7790,(R (R Z485 u12 12) u26 26)⟩,⟨Z1341,Z4882,Z1341,Z1341⟩,⟨Z2351,Z5862,Z2351,Z2351⟩,⟨(R u63 Z3128 63),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4246,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5185,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z6200,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3266 63),(R Z7234 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,(R (R Z7496 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z952,(R Z4528 u106 106),Z952,Z952⟩,⟨Z1990,(R Z5393 u112 112),Z1990,Z1990⟩,⟨(R u63 Z2808 63),Z6658,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3830,Z7627,(R u79 Z335 79)⟩,⟨Z1112,Z4732,Z1112,Z1112⟩,⟨Z2212,(R Z5659 u112 112),Z2212,Z2212⟩,⟨(R u90 Z2998 90),Z6908,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4042,Z7839,(R u79 Z555 79)⟩,⟨Z1393,Z5057,Z1393,Z1393⟩,⟨Z2401,Z5963,Z2401,Z2401⟩,⟨Z3194,(R Z7131 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z737 15),(R Z4300 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,Z5205,Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,Z7263,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),(R Z4354 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1827 36),Z5260,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2698 u100 100),(R (R Z6398 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3654,(R (R (R Z7527 u24 24) u88 88) u98 98),(R u1 Z201 1)⟩,⟨(R Z996 u24 24),Z4638,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u36 Z2048 36),(R Z5450 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2870,Z6755,Z2870,Z2870⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3879,(R (R Z7749 u98 98) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1235,Z4786,Z1235,Z1235⟩,⟨(R u36 Z2253 36),(R Z5747 u112 112),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3062 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4164 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1499,Z5086,Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3223 94),Z7171,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R (R Z7398 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4444 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,(R Z5297 u106 106),Z1885,Z1885⟩,⟨Z2753,(R Z6535 u98 98),Z2753,Z2753⟩⟩,⟨⟨Z264,Z3710,(R (R (R Z7550 u24 24) u88 88) u104 104),Z264⟩,⟨Z1038,(R Z4668 u106 106),Z1038,Z1038⟩,⟨(R Z2133 u106 106),(R Z5491 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2912,(R (R Z6804 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z3966,(R Z7767 u98 98),(R u65 Z446 65)⟩,⟨Z1287,Z4836,Z1287,Z1287⟩,⟨Z2328,(R Z5844 u106 106),Z2328,Z2328⟩,⟨Z3105,Z7034,Z3105,Z3105⟩⟩,⟨⟨(R Z694 u30 30),Z4206,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1542 94),Z5146,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2543 49),Z6146,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,Z7459,(R u65 Z67 65)⟩,⟨Z917,(R Z4488 u106 106),Z917,Z917⟩,⟨(R u102 Z1960 102),Z5340,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2789 102),Z6580,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3764,(R (R Z7566 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1076,Z4708,Z1076,Z1076⟩,⟨Z2151,(R Z5625 u106 106),Z2151,Z2151⟩,⟨Z2965,Z6855,Z2965,Z2965⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4018,(R Z7799 u104 104),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1355,(R Z4886 u106 106),Z1355,Z1355⟩,⟨Z2358,Z5867,Z2358,Z2358⟩,⟨(R u63 Z3140 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z715,Z4254,Z715,Z715⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5189 u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),Z6227,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3270 63),(R Z7248 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z139,Z3594,(R (R Z7500 u24 24) u88 88),Z139⟩,⟨Z964,Z4536,Z964,Z964⟩,⟨Z2002,(R Z5400 u106 106),Z2002,Z2002⟩,⟨(R u63 Z2820 63),Z6674,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R (R Z7653 u92 92) u104 104),(R u79 Z344 79)⟩,⟨(R u94 Z1122 94),Z4757,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2219,(R Z5694 u112 112),Z2219,Z2219⟩,⟨(R u90 Z3009 90),Z6916,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u76 Z595 76),Z4122,Z7851,(R u76 Z595 76)⟩,⟨Z1412,Z5062,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5983 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3201 u30 30),(R Z7135 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z743 79),Z4306,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z5214,Z1808,Z1808⟩,⟨Z2658,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2658,Z2658⟩,⟨Z3325,(R Z7276 u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R (R Z7314 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4359,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1831 36),Z5265,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2707 49),(R Z6412 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3668,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z225 65)⟩,⟨Z1012,Z4648,Z1012,Z1012⟩,⟨Z2084,Z5456,Z2084,Z2084⟩,⟨(R Z2882 u24 24),(R (R Z6765 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z406,Z3883,(R (R Z7753 u98 98) u104 104),Z406⟩,⟨(R Z1257 u26 26),(R Z4795 u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u76 Z2278 76),(R (R Z5819 u106 106) u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3085,(R (R Z6956 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z647 79),(R Z4174 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1530 94),(R Z5095 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2530 113),Z6083,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),Z7189,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R Z885 u26 26),(R Z4454 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1894 u38 38),(R Z5307 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,(R Z6547 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u102 Z277 102),Z3721,(R (R Z7554 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1051,(R Z4678 u112 112),Z1051,Z1051⟩,⟨Z2138,(R Z5499 u112 112),Z2138,Z2138⟩,⟨(R u49 Z2927 49),Z6814,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3982,(R Z7776 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1322 90),(R Z4855 u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2339,(R (R Z5849 u106 106) u112 112),Z2339,Z2339⟩,⟨Z3114,Z7048,Z3114,Z3114⟩⟩,⟨⟨Z702,(R Z4226 u106 106),Z702,Z702⟩,⟨(R u94 Z1546 94),(R Z5173 u106 106),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2547 49),Z6158,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,Z7478,(R u1 Z91 1)⟩,⟨Z935,Z4502,Z935,Z935⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5349,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u102 Z2793 102),Z6591,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3810,(R Z7591 u98 98),(R u15 Z314 15)⟩,⟨Z1095,(R Z4716 u112 112),Z1095,Z1095⟩,⟨Z2155,(R Z5635 u106 106),Z2155,Z2155⟩,⟨Z2977,(R Z6867 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z530 15),Z4026,(R Z7822 u104 104),(R u15 Z530 15)⟩,⟨Z1364,(R Z4894 u112 112),Z1364,Z1364⟩,⟨Z2367,(R Z5871 u112 112),Z2367,Z2367⟩,⟨(R u127 Z3154 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4268,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,Z5193,Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z6283,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3274 63),(R Z7253 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3614,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u36 Z160 36)⟩,⟨Z969,Z4544,Z969,Z969⟩,⟨(R Z2024 u104 104),Z5406,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),Z6690,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,Z3858,(R (R Z7734 u98 98) u104 104),Z366⟩,⟨(R Z1150 u24 24),Z4768,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2230,(R Z5728 u112 112),Z2230,Z2230⟩,⟨(R u63 Z3024 63),Z6933,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4128,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1447,Z5071,Z1447,Z1447⟩,⟨Z2465,Z5995,Z2465,Z2465⟩,⟨Z3211,Z7146,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),Z4320,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z5235,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2667 36),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3357,Z7286,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R (R Z7318 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4366,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1835 36),(R Z5288 u112 112),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2732 113),(R (R Z6456 u92 92) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R (R Z7536 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1020 u92 92),(R (R Z4657 u106 106) u112 112),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2108,Z5461,Z2108,Z2108⟩,⟨Z2886,(R (R (R Z6796 u24 24) u88 88) u98 98),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z415 1),Z3895,(R Z7757 u98 98),(R u1 Z415 1)⟩,⟨(R u90 Z1264 90),Z4802,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2303,(R Z5832 u112 112),Z2303,Z2303⟩,⟨Z3092,(R Z6995 u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z658 79),Z4184,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1534 94),Z5101,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2534 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),(R Z7195 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R (R Z7408 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R Z889 u26 26),Z4464,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1900 102),Z5311,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2776 u38 38),(R Z6555 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3746,(R (R Z7558 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1063,Z4688,Z1063,Z1063⟩,⟨Z2143,Z5506,Z2143,Z2143⟩,⟨(R u113 Z2946 113),(R Z6843 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3990,(R Z7780 u104 104),(R (R Z480 u12 12) u26 26)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4878,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2345,(R Z5853 u112 112),Z2345,Z2345⟩,⟨(R Z3122 u92 92),(R Z7058 u98 98),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z706,(R Z4240 u112 112),Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3261 127),Z7221,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u65 Z116 65)⟩,⟨Z948,Z4512,Z948,Z948⟩,⟨Z1977,(R Z5369 u112 112),Z1977,Z1977⟩,⟨(R u102 Z2798 102),Z6611,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3826,Z7618,(R u15 Z320 15)⟩,⟨Z1108,Z4724,Z1108,Z1108⟩,⟨Z2191,(R Z5643 u112 112),Z2191,Z2191⟩,⟨(R Z2990 u26 26),Z6902,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4034 u112 112),(R Z7831 u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1388 u92 92),(R Z4899 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2383 102),Z5931,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3165 127),(R Z7114 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4286 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5200,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6311 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),(R Z7258 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3618,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u76 Z175 76)⟩,⟨Z974,Z4552,Z974,Z974⟩,⟨Z2029,(R Z5413 u112 112),Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z6703,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3864,(R Z7738 u98 98),(R Z376 u24 24)⟩,⟨Z1168,Z4773,Z1168,Z1168⟩,⟨Z2240,(R (R Z5734 u106 106) u112 112),Z2240,Z2240⟩,⟨(R u63 Z3037 63),(R Z6939 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4140,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1470 u30 30),Z5076,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2478,Z6008,Z2478,Z2478⟩,⟨Z3215,Z7159,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z751 79),Z4328,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1819 36),(R Z5243 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2684,(R (R Z6379 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3380,Z7291,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,Z7303,(R u1 Z5 1)⟩,⟨Z758,Z4348,Z758,Z758⟩,⟨(R u36 Z1824 36),(R Z5254 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2695,(R (R Z6392 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R Z190 u100 100),Z3637,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R Z190 u100 100)⟩,⟨Z985,Z4632,Z985,Z985⟩,⟨Z2039,Z5440,Z2039,Z2039⟩,⟨(R u127 Z2852 127),(R Z6738 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z390,Z3875,(R Z7744 u98 98),Z390⟩,⟨(R Z1179 u88 88),Z4782,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2247 36),(R Z5743 u112 112),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3056 127),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4158,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1481 94),Z5083,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2518 49),Z6028,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3220,Z7167,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7358 u98 98),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4428,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1843 36),(R (R Z5294 u106 106) u112 112),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2744 113),(R Z6479 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3703,(R (R (R Z7547 u24 24) u88 88) u104 104),Z247⟩,⟨Z1031,(R Z4662 u106 106),Z1031,Z1031⟩,⟨Z2128,(R Z5488 u106 106),Z2128,Z2128⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6801 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3946 u106 106),(R Z7764 u98 98),(R u65 Z437 65)⟩,⟨Z1274,Z4812,Z1274,Z1274⟩,⟨Z2319,(R Z5840 u106 106),Z2319,Z2319⟩,⟨Z3097,Z7026,Z3097,Z3097⟩⟩,⟨⟨Z689,Z4191,Z689,Z689⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5143,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2540 113),Z6135,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z7205 u24 24) u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R Z7430 u92 92),(R u65 Z63 65)⟩,⟨(R u90 Z907 90),Z4482,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1923,(R Z5323 u112 112),Z1923,Z1923⟩,⟨(R u102 Z2782 102),Z6571,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3761,(R (R Z7563 u24 24) u88 88),(R u102 Z293 102)⟩,⟨Z1072,Z4700,Z1072,Z1072⟩,⟨Z2148,(R Z5601 u106 106),Z2148,Z2148⟩,⟨(R u113 Z2956 113),Z6851,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4004,Z7793,(R u76 Z486 76)⟩,⟨Z1343,(R Z4883 u106 106),Z1343,Z1343⟩,⟨Z2352,(R Z5863 u112 112),Z2352,Z2352⟩,⟨(R u63 Z3136 63),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z712,Z4248,Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5186,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2574 113),(R Z6206 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3267 63),(R Z7235 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3586,(R (R Z7497 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z960,Z4530,Z960,Z960⟩,⟨Z1993,Z5394,Z1993,Z1993⟩,⟨(R u63 Z2811 63),Z6659,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R (R Z7646 u92 92) u98 98),(R u79 Z340 79)⟩,⟨(R u94 Z1119 94),Z4751,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2214,Z5660,Z2214,Z2214⟩,⟨Z3002,(R Z6910 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),Z4044,Z7841,(R u79 Z556 79)⟩,⟨Z1399,Z5058,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5964,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3198,(R Z7132 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z738 15),Z4301,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u36 Z1770 36),Z5206,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2645,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2645,Z2645⟩,⟨Z3321,Z7264,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R (R (R Z7310 u24 24) u88 88) u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z4356 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1828 36),(R Z5261 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2699 u100 100),(R (R Z6399 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3656,(R (R (R Z7528 u24 24) u88 88) u98 98),(R u1 Z211 1)⟩,⟨Z999,Z4640,Z999,Z999⟩,⟨(R u36 Z2049 36),Z5451,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2871,Z6760,Z2871,Z2871⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3880,(R (R Z7750 u98 98) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1247,Z4788,Z1247,Z1247⟩,⟨Z2254,(R Z5748 u112 112),Z2254,Z2254⟩,⟨(R u127 Z3063 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5087,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2527 113),(R Z6063 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,Z7173,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R (R Z7399 u24 24) u88 88) u92 92),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4446,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R Z5299 u112 112),Z1886,Z1886⟩,⟨Z2755,(R Z6536 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R Z270 u38 38),Z3716,(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z270 u38 38)⟩,⟨Z1046,(R Z4670 u106 106),Z1046,Z1046⟩,⟨(R Z2134 u106 106),(R Z5492 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2914 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3971,(R Z7768 u98 98),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4851,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2329,(R Z5846 u106 106),Z2329,Z2329⟩,⟨Z3108,(R (R Z7039 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z695 u30 30),Z4210,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z5165 u106 106),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2544 49),Z6147,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,(R Z7470 u104 104),(R u65 Z69 65)⟩,⟨Z922,Z4496,Z922,Z922⟩,⟨(R u102 Z1970 102),Z5341,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2790,Z6583,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z305 15),Z3765,(R Z7572 u92 92),(R u15 Z305 15)⟩,⟨Z1082,(R Z4710 u112 112),Z1082,Z1082⟩,⟨Z2152,(R Z5628 u112 112),Z2152,Z2152⟩,⟨Z2966,(R Z6863 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4020,Z7804,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1356,(R Z4887 u106 106),Z1356,Z1356⟩,⟨Z2360,Z5868,Z2360,Z2360⟩,⟨(R u127 Z3151 127),(R (R Z7090 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4255,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1629 u30 30),Z5190,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2598 49),Z6235,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3271 63),(R (R Z7250 u98 98) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z141,Z3595,(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),Z141⟩,⟨Z965,(R Z4538 u112 112),Z965,Z965⟩,⟨Z2015,(R Z5401 u106 106),Z2015,Z2015⟩,⟨(R u63 Z2821 63),Z6675,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,(R Z7674 u92 92),(R u79 Z346 79)⟩,⟨(R Z1125 u88 88),(R Z4761 u106 106),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2223,Z5696,Z2223,Z2223⟩,⟨(R Z3012 u106 106),Z6917,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z600 76),Z4125,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1416 u26 26),(R Z5066 u106 106),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5984 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,(R Z7136 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z744 79),Z4308,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,(R Z5215 u106 106),Z1809,Z1809⟩,⟨(R u36 Z2664 36),(R (R Z6366 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3326,Z7279,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R (R Z7315 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4360,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1832 36),Z5266,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2719 49),Z6416,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3670,(R (R Z7533 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4652 u106 106),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2089,(R Z5457 u106 106),Z2089,Z2089⟩,⟨(R Z2883 u24 24),(R (R Z6779 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R Z7754 u98 98),(R u1 Z408 1)⟩,⟨(R Z1259 u26 26),Z4796,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5820 u106 106),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3086,(R (R Z6957 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),(R Z4176 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5098 u112 112),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2531 113),Z6091,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),(R Z7190 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R (R Z7405 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z886 u26 26),(R Z4456 u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1896 u38 38),(R Z5308 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2771,(R Z6548 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u102 Z282 102),Z3733,(R (R Z7555 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1052,(R Z4680 u112 112),Z1052,Z1052⟩,⟨Z2139,(R Z5503 u112 112),Z2139,Z2139⟩,⟨(R u49 Z2932 49),Z6815,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,Z3984,(R Z7777 u104 104),Z455⟩,⟨(R u90 Z1323 90),Z4856,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2342,(R Z5850 u106 106),Z2342,Z2342⟩,⟨(R Z3119 u92 92),Z7049,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u94 Z703 94),Z4230,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1550 94),(R (R Z5174 u106 106) u112 112),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2548 49),Z6159,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3258 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,Z7484,(R u1 Z92 1)⟩,⟨Z937,Z4504,Z937,Z937⟩,⟨(R (R u102 Z1974 102) u104 104),Z5350,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2794,Z6595,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z315 15),Z3813,Z7601,(R u15 Z315 15)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4718 u112 112),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2156,(R Z5636 u106 106),Z2156,Z2156⟩,⟨Z2979,Z6884,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z531 15),Z4028,(R Z7823 u104 104),(R u15 Z531 15)⟩,⟨Z1366,Z4895,Z1366,Z1366⟩,⟨(R Z2369 u38 38),Z5903,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3162 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4270,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5195,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3291 127),(R Z7254 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3615,(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z162 u12 12)⟩,⟨Z970,Z4546,Z970,Z970⟩,⟨(R Z2025 u104 104),(R Z5408 u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),Z6691,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z368,Z3859,(R Z7735 u98 98),Z368⟩,⟨(R Z1153 u24 24),Z4769,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,Z5729,Z2236,Z2236⟩,⟨(R u63 Z3025 63),(R Z6934 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4130,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1464,Z5072,Z1464,Z1464⟩,⟨Z2475,Z5996,Z2475,Z2475⟩,⟨(R u94 Z3212 94),Z7151,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4322,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z5236,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2678,Z2678⟩,⟨Z3372,Z7288,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R (R Z7319 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4368,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1836 36),Z5289,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2733 113),(R Z6458 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R (R Z7537 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4658 u106 106) u112 112),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2109,Z5462,Z2109,Z2109⟩,⟨Z2896,(R (R Z6797 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z420 1),Z3907,(R Z7758 u98 98),(R u1 Z420 1)⟩,⟨(R u90 Z1265 90),(R Z4806 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2304,(R Z5833 u112 112),Z2304,Z2304⟩,⟨Z3093,(R Z6999 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z659 79),Z4186,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1535 94),Z5116,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2535 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3242 63),Z7198,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R (R Z7409 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u90 Z901 90),Z4466,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1901 102),Z5312,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2777 u38 38),(R Z6559 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3756,(R (R Z7559 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1064,Z4692,Z1064,Z1064⟩,⟨Z2144,Z5507,Z2144,Z2144⟩,⟨(R u113 Z2947 113),(R Z6845 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3992,(R Z7781 u104 104),(R (R Z482 u12 12) u26 26)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4879 u112 112),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2347,(R Z5857 u112 112),Z2347,Z2347⟩,⟨(R Z3123 u92 92),Z7062,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u94 Z707 94),Z4241,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5179 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6195 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),Z7223,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R (R (R Z7491 u24 24) u88 88) u98 98),(R u65 Z117 65)⟩,⟨Z949,Z4522,Z949,Z949⟩,⟨Z1978,Z5370,Z1978,Z1978⟩,⟨(R u102 Z2799 102),Z6619,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3827,Z7619,(R u79 Z328 79)⟩,⟨Z1109,Z4726,Z1109,Z1109⟩,⟨Z2197,(R Z5648 u112 112),Z2197,Z2197⟩,⟨(R Z2991 u26 26),(R (R Z6903 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4036 u112 112),Z7833,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1389 u92 92),(R Z4900 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2384,Z5935,Z2384,Z2384⟩,⟨(R u127 Z3166 127),(R Z7117 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4294,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5201 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6323 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3297 127),Z7260,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3619,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u76 Z178 76)⟩,⟨Z978,(R Z4622 u106 106),Z978,Z978⟩,⟨(R u36 Z2035 36),(R Z5414 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2846 127),Z6714,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3866,(R Z7739 u98 98),(R Z377 u24 24)⟩,⟨Z1171,Z4776,Z1171,Z1171⟩,⟨Z2241,(R Z5735 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3045 127),Z6942,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4142,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1471 u30 30),Z5077,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2479,Z6011,Z2479,Z2479⟩,⟨(R u94 Z3216 94),Z7160,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z752 79),Z4338,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1820 36),Z5244,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2686,(R (R Z6382 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3392,Z7292,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,Z7305,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4350,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1825 36),Z5255,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2696 u100 100),(R (R Z6394 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R (R (R Z7525 u24 24) u88 88) u98 98),(R u1 Z195 1)⟩,⟨Z986,(R Z4634 u112 112),Z986,Z986⟩,⟨Z2040,Z5443,Z2040,Z2040⟩,⟨Z2855,(R (R Z6750 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z400 u88 88),Z3876,(R Z7747 u98 98),(R Z400 u88 88)⟩,⟨(R Z1180 u88 88),Z4783,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2248,Z5744,Z2248,Z2248⟩,⟨(R u127 Z3057 127),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4160,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1482 94),(R Z5084 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2524 49),Z6031,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3221 94),Z7168,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R Z7361 u98 98),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4438,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1844 36),(R Z5295 u106 106),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u113 Z2745 113),(R Z6483 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3704,(R (R (R Z7548 u24 24) u88 88) u104 104),Z258⟩,⟨Z1032,(R Z4663 u106 106),Z1032,Z1032⟩,⟨(R Z2130 u106 106),(R Z5489 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6802 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3950,(R Z7765 u98 98),(R u65 Z440 65)⟩,⟨Z1277,Z4827,Z1277,Z1277⟩,⟨Z2326,(R Z5841 u106 106),Z2326,Z2326⟩,⟨Z3099,Z7032,Z3099,Z3099⟩⟩,⟨⟨(R Z692 u30 30),Z4202,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1540 94),(R Z5144 u112 112),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2541,Z6136,Z2541,Z2541⟩,⟨(R u127 Z3250 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R Z7432 u92 92),(R u65 Z64 65)⟩,⟨(R u90 Z908 90),Z4484,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1958 102),Z5325,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2783,(R Z6576 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z294,Z3762,(R (R Z7564 u24 24) u88 88),Z294⟩,⟨Z1074,Z4704,Z1074,Z1074⟩,⟨Z2149,Z5602,Z2149,Z2149⟩,⟨(R u113 Z2958 113),Z6852,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4006,Z7795,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1344,(R Z4884 u106 106),Z1344,Z1344⟩,⟨Z2354,(R Z5864 u112 112),Z2354,Z2354⟩,⟨(R u63 Z3137 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4250,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1606,(R Z5187 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2576 113),Z6211,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3268 63),(R Z7236 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R (R Z7498 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z961,Z4532,Z961,Z961⟩,⟨Z1999,(R Z5397 u106 106),Z1999,Z1999⟩,⟨(R u63 Z2814 63),Z6663,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,(R (R Z7648 u92 92) u98 98),(R u79 Z341 79)⟩,⟨(R u94 Z1120 94),Z4752,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2217,(R (R Z5689 u106 106) u112 112),Z2217,Z2217⟩,⟨(R u90 Z3004 90),Z6913,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4046,Z7845,(R u79 Z557 79)⟩,⟨Z1401,Z5060,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5974 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3199 u30 30),(R Z7133 u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z741 15),Z4302,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1772 36),Z5207,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2647,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2647,Z2647⟩,⟨Z3323,(R Z7273 u104 104),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R (R Z7312 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),Z4357,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1829 36),Z5262,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2700,(R Z6402 u92 92),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3661,(R (R (R Z7529 u24 24) u88 88) u98 98),(R u1 Z213 1)⟩,⟨Z1000,Z4644,Z1000,Z1000⟩,⟨Z2050,Z5452,Z2050,Z2050⟩,⟨Z2880,Z6761,Z2880,Z2880⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3881,(R (R Z7751 u98 98) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1248,Z4791,Z1248,Z1248⟩,⟨(R u36 Z2256 36),(R Z5749 u112 112),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3071,(R (R Z6954 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),Z4170,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1528 94),Z5090,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2528 113),Z6067,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R (R (R Z7401 u24 24) u88 88) u98 98),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4450,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),Z5300,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2762,(R Z6539 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R Z272 u38 38),Z3718,(R (R Z7552 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1048,(R Z4672 u106 106),Z1048,Z1048⟩,⟨Z2135,(R Z5493 u106 106),Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6809,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3978,Z7770,(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4852 u106 106),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2330,(R (R Z5847 u106 106) u112 112),Z2330,Z2330⟩,⟨Z3109,(R Z7043 u98 98),Z3109,Z3109⟩⟩,⟨⟨(R Z696 u30 30),Z4212,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z5168 u112 112),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2545 49),Z6150,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),(R (R Z7210 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3543,(R Z7472 u104 104),(R Z87 u98 98)⟩,⟨Z925,(R Z4498 u112 112),Z925,Z925⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5345 u106 106),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u102 Z2791 102),Z6584,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,(R Z7574 u92 92),(R u15 Z308 15)⟩,⟨Z1083,(R Z4712 u112 112),Z1083,Z1083⟩,⟨Z2153,Z5630,Z2153,Z2153⟩,⟨Z2968,(R Z6864 u104 104),Z2968,Z2968⟩⟩,⟨⟨Z512,(R Z4022 u106 106),Z7814,Z512⟩,⟨Z1357,(R Z4888 u106 106),Z1357,Z1357⟩,⟨Z2361,(R Z5869 u112 112),Z2361,Z2361⟩,⟨(R u127 Z3152 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4262,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5191,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2609 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3272 63),(R Z7251 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z153,Z3596,(R (R (R Z7503 u24 24) u88 88) u92 92),Z153⟩,⟨Z966,(R Z4540 u112 112),Z966,Z966⟩,⟨Z2016,(R Z5404 u112 112),Z2016,Z2016⟩,⟨(R u63 Z2823 63),Z6679,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z349,Z3849,(R Z7677 u92 92),Z349⟩,⟨Z1129,(R Z4764 u112 112),Z1129,Z1129⟩,⟨Z2224,(R Z5698 u112 112),Z2224,Z2224⟩,⟨Z3018,(R (R Z6918 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z602 76),Z4126,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5069 u112 112),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5991 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,Z7139,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z745 79),Z4310,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1810,Z5216,Z1810,Z1810⟩,⟨Z2665,(R (R Z6370 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3327,Z7282,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R (R Z7316 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),Z4362,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1833 36),Z5267,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2727 113),Z6439,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R (R Z7534 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4654 u106 106),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2104,Z5458,Z2104,Z2104⟩,⟨(R Z2884 u24 24),(R (R Z6793 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R Z7755 u98 98),(R u1 Z411 1)⟩,⟨(R Z1260 u26 26),Z4797,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R Z5824 u112 112),Z2295,Z2295⟩,⟨Z3087,(R (R Z6958 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z656 79),Z4178,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5099,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2532 113),Z6103,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3238 63),(R Z7192 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R (R Z7406 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z887,Z4458,Z887,Z887⟩,⟨Z1897,(R Z5309 u112 112),Z1897,Z1897⟩,⟨(R Z2774 u38 38),(R Z6551 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3735,(R (R Z7556 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1053,Z4682,Z1053,Z1053⟩,⟨Z2141,(R Z5504 u112 112),Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R Z6839 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,Z3986,(R Z7778 u104 104),Z459⟩,⟨(R u90 Z1324 90),Z4857,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,(R Z5851 u106 106),Z2343,Z2343⟩,⟨(R Z3120 u92 92),Z7052,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z704,Z4234,Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6162,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,Z7485,(R u1 Z104 1)⟩,⟨Z940,Z4508,Z940,Z940⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5360,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u102 Z2795 102),Z6600,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3817,Z7602,(R u15 Z317 15)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4720 u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2162,(R Z5637 u106 106),Z2162,Z2162⟩,⟨(R Z2988 u26 26),(R (R Z6887 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4030,(R Z7826 u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1367,Z4897,Z1367,Z1367⟩,⟨(R Z2373 u38 38),(R Z5907 u92 92),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3163 127),(R (R Z7108 u92 92) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4272,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5196,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6299,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3292 127),(R Z7255 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3616,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u76 Z172 76)⟩,⟨Z972,Z4548,Z972,Z972⟩,⟨(R Z2027 u104 104),Z5411,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),Z6694,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3860,(R Z7736 u98 98),(R Z374 u24 24)⟩,⟨(R Z1154 u24 24),Z4771,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,Z5730,Z2237,Z2237⟩,⟨(R u63 Z3031 63),(R Z6936 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4132,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1465,Z5073,Z1465,Z1465⟩,⟨Z2476,(R Z6004 u104 104),Z2476,Z2476⟩,⟨(R u94 Z3213 94),(R Z7152 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4324,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),Z5239,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2680,Z2680⟩,⟨Z3375,Z7289,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R Z7320 u92 92),(R u65 Z26 65)⟩,⟨Z811,Z4422,Z811,Z811⟩,⟨(R u36 Z1837 36),Z5290,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2738 113),(R Z6459 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3688,(R (R Z7538 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z4659 u106 106) u112 112),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2121,Z5463,Z2121,Z2121⟩,⟨(R Z2906 u104 104),(R (R Z6798 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z424 1),Z3911,(R Z7759 u98 98),(R u1 Z424 1)⟩,⟨(R u90 Z1267 90),Z4807,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2312,(R Z5834 u112 112),Z2312,Z2312⟩,⟨Z3094,(R Z7000 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z660 79),Z4188,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1536 94),(R Z5120 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),Z6118,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3244 63),Z7199,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R (R Z7410 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z902,Z4468,Z902,Z902⟩,⟨(R u102 Z1905 102),Z5315,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2778 u38 38),(R Z6563 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3758,(R (R Z7560 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1069,(R Z4694 u112 112),Z1069,Z1069⟩,⟨Z2145,Z5508,Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R Z6847 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3998,Z7782,(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1334 90),Z4880,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2348,(R Z5858 u112 112),Z2348,Z2348⟩,⟨Z3124,Z7067,Z3124,Z3124⟩⟩,⟨⟨Z708,Z4242,Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6196 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,Z7224,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z118 65)⟩,⟨Z950,Z4524,Z950,Z950⟩,⟨Z1980,Z5371,Z1980,Z1980⟩,⟨Z2801,(R Z6636 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z331 79),Z3828,Z7620,(R u79 Z331 79)⟩,⟨(R u94 Z1110 94),Z4728,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2210,Z5650,Z2210,Z2210⟩,⟨Z2992,(R Z6905 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),Z4038,Z7836,(R u79 Z550 79)⟩,⟨(R Z1390 u92 92),Z4901,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2394 102),Z5939,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3175,(R Z7128 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z734 15),Z4296,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5202,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6339,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3299 127),Z7261,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z179,Z3620,(R (R (R Z7511 u24 24) u88 88) u92 92),Z179⟩,⟨Z979,(R Z4624 u106 106),Z979,Z979⟩,⟨(R u36 Z2036 36),Z5415,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2847 127),(R (R Z6717 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3868,(R Z7740 u98 98),(R Z378 u24 24)⟩,⟨Z1174,(R Z4777 u106 106),Z1174,Z1174⟩,⟨Z2242,(R Z5736 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3049 127),Z6943,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4144,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u94 Z1478 94),Z5080,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2510 49),Z6012,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3217,Z7162,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z753 79),Z4340,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1821 36),Z5246,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2688,(R (R Z6383 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3393,(R (R Z7293 u24 24) u88 88),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R (R Z7307 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z4352,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1826 36),Z5256,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2697 u100 100),(R (R Z6395 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R (R (R Z7526 u24 24) u88 88) u98 98),(R u1 Z200 1)⟩,⟨Z990,(R Z4636 u112 112),Z990,Z990⟩,⟨(R u36 Z2047 36),(R Z5447 u106 106),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2859,(R Z6754 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R Z401 u104 104),Z3878,(R (R Z7748 u98 98) u104 104),(R Z401 u104 104)⟩,⟨Z1181,Z4784,Z1181,Z1181⟩,⟨(R u36 Z2250 36),Z5746,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3061 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4162 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,Z5085,Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6043,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3222 94),Z7169,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,Z7387,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4440,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,(R Z5296 u106 106),Z1871,Z1871⟩,⟨Z2750,(R Z6486 u92 92),Z2750,Z2750⟩⟩,⟨⟨Z261,Z3706,(R (R (R Z7549 u24 24) u88 88) u104 104),Z261⟩,⟨Z1037,(R Z4664 u106 106),Z1037,Z1037⟩,⟨(R Z2131 u106 106),(R (R Z5490 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6803 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3954,(R Z7766 u98 98),(R u65 Z441 65)⟩,⟨Z1280,(R Z4831 u106 106),Z1280,Z1280⟩,⟨Z2327,(R (R Z5843 u106 106) u112 112),Z2327,Z2327⟩,⟨Z3100,Z7033,Z3100,Z3100⟩⟩,⟨⟨Z693,Z4204,Z693,Z693⟩,⟨(R u94 Z1541 94),Z5145,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2542 49),(R Z6144 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,(R Z7451 u98 98),(R u65 Z66 65)⟩,⟨Z913,(R Z4486 u106 106),Z913,Z913⟩,⟨(R u102 Z1959 102),Z5326,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2787 102),Z6579,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z300,Z3763,(R (R Z7565 u24 24) u88 88),Z300⟩,⟨Z1075,Z4706,Z1075,Z1075⟩,⟨Z2150,(R Z5604 u112 112),Z2150,Z2150⟩,⟨Z2961,Z6853,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z496 76),Z4008,(R Z7797 u104 104),(R u76 Z496 76)⟩,⟨Z1349,(R (R Z4885 u106 106) u112 112),Z1349,Z1349⟩,⟨Z2355,(R Z5865 u112 112),Z2355,Z2355⟩,⟨(R u63 Z3139 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4252,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5188 u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2593 u98 98),Z6215,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u63 Z3269 63),(R Z7237 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R (R Z7499 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z963,Z4534,Z963,Z963⟩,⟨Z2001,(R (R Z5399 u106 106) u112 112),Z2001,Z2001⟩,⟨(R u63 Z2815 63),Z6667,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3842,(R (R Z7651 u92 92) u98 98),(R u79 Z343 79)⟩,⟨Z1121,Z4753,Z1121,Z1121⟩,⟨Z2218,(R Z5690 u106 106),Z2218,Z2218⟩,⟨(R u90 Z3006 90),Z6914,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u76 Z593 76),Z4048,Z7850,(R u76 Z593 76)⟩,⟨Z1403,Z5061,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5982 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3200 u30 30),(R Z7134 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z742 79),Z4303,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,Z5211,Z1782,Z1782⟩,⟨Z2652,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2652,Z2652⟩,⟨Z3324,(R Z7275 u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z4358,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1830 36),(R Z5264 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2706 49),(R Z6411 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,(R (R (R Z7530 u24 24) u88 88) u98 98),(R u65 Z221 65)⟩,⟨Z1006,Z4646,Z1006,Z1006⟩,⟨Z2083,Z5453,Z2083,Z2083⟩,⟨(R Z2881 u24 24),Z6763,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3882,(R (R Z7752 u98 98) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),(R Z4792 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2259 36),Z5750,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3080,(R (R Z6955 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z646 79),Z4172,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1529 94),Z5091,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2529 113),Z6079,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3233 63),(R (R Z7188 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R Z7402 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z864,Z4452,Z864,Z864⟩,⟨(R Z1893 u38 38),(R Z5303 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,(R (R Z6544 u98 98) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z276,Z3719,(R (R Z7553 u24 24) u88 88),Z276⟩,⟨Z1049,Z4676,Z1049,Z1049⟩,⟨Z2137,(R Z5495 u112 112),Z2137,Z2137⟩,⟨(R u49 Z2921 49),Z6812,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3980,Z7775,(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4853,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2338,(R (R Z5848 u106 106) u112 112),Z2338,Z2338⟩,⟨Z3111,Z7047,Z3111,Z3111⟩⟩,⟨⟨(R Z697 u30 30),Z4222,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5169,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2546 49),Z6151,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3256 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3553,Z7475,(R u1 Z90 1)⟩,⟨Z926,(R Z4500 u112 112),Z926,Z926⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z5348 u112 112),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2792,Z6587,Z2792,Z2792⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R Z7575 u92 92),(R u15 Z309 15)⟩,⟨Z1086,(R Z4714 u112 112),Z1086,Z1086⟩,⟨Z2154,(R (R Z5634 u106 106) u112 112),Z2154,Z2154⟩,⟨Z2976,(R Z6866 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z525 15),(R Z4024 u106 106),(R Z7819 u104 104),(R u15 Z525 15)⟩,⟨Z1361,(R Z4890 u112 112),Z1361,Z1361⟩,⟨Z2364,(R Z5870 u112 112),Z2364,Z2364⟩,⟨(R u127 Z3153 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,Z4266,Z719,Z719⟩,⟨(R (R Z1657 u88 88) u92 92),Z5192,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2610 49),Z6279,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3273 63),(R Z7252 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3613,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u36 Z154 36)⟩,⟨Z967,Z4542,Z967,Z967⟩,⟨Z2022,Z5405,Z2022,Z2022⟩,⟨(R u63 Z2824 63),Z6683,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z353,Z3854,(R Z7683 u92 92),Z353⟩,⟨Z1141,Z4765,Z1141,Z1141⟩,⟨Z2229,(R Z5702 u112 112),Z2229,Z2229⟩,⟨(R u63 Z3023 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4127,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5070,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5992 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3210 94),Z7144,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4318,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R Z5218 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2666 36),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3328,Z7284,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R (R Z7317 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4364,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1834 36),(R Z5285 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2731 113),(R (R Z6455 u92 92) u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R (R Z7535 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1019 u88 88),(R Z4656 u106 106),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2107,(R Z5460 u112 112),Z2107,Z2107⟩,⟨(R Z2885 u24 24),(R (R (R Z6794 u24 24) u88 88) u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R Z7756 u98 98),(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),Z4801,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,(R Z5828 u112 112),Z2300,Z2300⟩,⟨Z3091,(R Z6980 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),Z4180,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5100,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2533 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3239 63),Z7193,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,(R (R Z7407 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z888 u26 26),Z4460,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1899 102),Z5310,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2775,(R Z6553 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z285,Z3739,(R (R Z7557 u24 24) u88 88),Z285⟩,⟨Z1059,Z4684,Z1059,Z1059⟩,⟨Z2142,(R Z5505 u112 112),Z2142,Z2142⟩,⟨(R u113 Z2943 113),(R (R Z6841 u98 98) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z477,Z3988,(R Z7779 u104 104),Z477⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z4876 u106 106),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2344,(R Z5852 u106 106),Z2344,Z2344⟩,⟨(R Z3121 u92 92),(R (R Z7054 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4238 u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5176 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z6166,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3260 127),Z7218,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,Z7486,(R u65 Z115 65)⟩,⟨Z941,Z4510,Z941,Z941⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z5366 u106 106),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u102 Z2796 102),Z6607,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3823,(R Z7612 u104 104),(R u15 Z318 15)⟩,⟨(R u94 Z1107 94),Z4722,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2189,(R Z5639 u112 112),Z2189,Z2189⟩,⟨(R Z2989 u26 26),(R Z6891 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4032,(R Z7827 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1382,(R Z4898 u112 112),Z1382,Z1382⟩,⟨(R u102 Z2382 102),(R Z5915 u98 98),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3164 127),(R Z7112 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4282,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5197,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6303 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3294 127),(R Z7256 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z173,Z3617,(R (R (R Z7508 u24 24) u88 88) u92 92),Z173⟩,⟨Z973,Z4550,Z973,Z973⟩,⟨(R Z2028 u104 104),(R Z5412 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),Z6698,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z375,Z3861,(R Z7737 u98 98),Z375⟩,⟨Z1167,Z4772,Z1167,Z1167⟩,⟨Z2238,(R Z5733 u106 106),Z2238,Z2238⟩,⟨(R u63 Z3036 63),Z6937,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4138,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1468 u30 30),Z5075,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2477,Z6007,Z2477,Z2477⟩,⟨Z3214,Z7158,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z750 79),Z4326,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5240 u106 106),Z1817,Z1817⟩,⟨Z2682,(R (R Z6378 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3378,Z7290,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,Z7329,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4424,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1838 36),(R Z5292 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2739 113),(R Z6460 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R (R Z7541 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1023,(R (R Z4660 u106 106) u112 112),Z1023,Z1023⟩,⟨Z2122,(R Z5481 u106 106),Z2122,Z2122⟩,⟨(R Z2907 u88 88),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3930,(R Z7762 u98 98),(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),(R Z4809 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2316,Z5836,Z2316,Z2316⟩,⟨Z3095,Z7007,Z3095,Z3095⟩⟩,⟨⟨Z669,Z4189,Z669,Z669⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5125,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2537 113),(R Z6122 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),(R (R Z7202 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R Z7411 u92 92),(R u1 Z45 1)⟩,⟨(R u90 Z904 90),Z4470,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1906 102),Z5316,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2779 u38 38),(R Z6566 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3759,(R (R Z7561 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1070,(R Z4696 u112 112),Z1070,Z1070⟩,⟨Z2146,(R Z5591 u106 106),Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z6849 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4000,Z7786,(R Z484 u26 26)⟩,⟨(R (R u90 Z1338 90) u92 92),Z4881,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2349,(R Z5859 u112 112),Z2349,Z2349⟩,⟨(R u63 Z3127 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,Z4243,Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5184,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2571 113),Z6199,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3265 63),(R Z7233 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R (R Z7495 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z951,(R Z4526 u106 106),Z951,Z951⟩,⟨Z1989,(R Z5390 u106 106),Z1989,Z1989⟩,⟨Z2806,Z6655,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3829,Z7623,(R u79 Z334 79)⟩,⟨(R u94 Z1111 94),Z4730,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2211,Z5652,Z2211,Z2211⟩,⟨(R u90 Z2995 90),(R Z6907 u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4040,Z7838,(R u79 Z551 79)⟩,⟨(R Z1392 u92 92),Z4902,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5960,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3177,(R Z7129 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z735 15),(R Z4298 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1737 u38 38),(R Z5204 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R Z3316 u112 112),Z7262,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3632,(R (R (R Z7522 u24 24) u88 88) u98 98),(R u76 Z181 76)⟩,⟨Z980,Z4628,Z980,Z980⟩,⟨(R u36 Z2037 36),Z5416,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2849 127),(R Z6721 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3873,(R (R Z7741 u98 98) u104 104),(R Z379 u24 24)⟩,⟨(R Z1176 u88 88),(R Z4780 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2243,(R Z5737 u106 106),Z2243,Z2243⟩,⟨(R u127 Z3050 127),Z6944,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4146,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R u94 Z1479 94),(R Z5081 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2511 49),Z6019,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3218 94),Z7163,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4342 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1822 36),Z5247,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2691,(R (R Z6386 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3395,Z7294,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35983 ok35983)
