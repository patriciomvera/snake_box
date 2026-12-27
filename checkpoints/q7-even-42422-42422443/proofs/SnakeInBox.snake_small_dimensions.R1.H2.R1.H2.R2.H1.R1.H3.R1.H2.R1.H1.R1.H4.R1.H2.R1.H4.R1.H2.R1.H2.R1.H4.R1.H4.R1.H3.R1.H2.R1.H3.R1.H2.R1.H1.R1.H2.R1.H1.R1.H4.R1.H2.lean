import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s27169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 9150512887853136592924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1843345) (lf 76972189581324) (lf 1843345) (lf 1843345)) (node (lf 16846332147) (lf 747674507984289804) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 1135024766928781398) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 16107044940) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733439179) (lf 105015708942372) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 1062930883168141332) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 927827290380009496) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 9150404814656219037748) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 1099000916973879352) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 1098969576328691750) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280084) (lf 963883575726948376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1008919572671742028) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 1099000919389798492) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 945866977925742660) (lf 3506479) (lf 3506479)))) (node (node (node (lf 873778601320824964) (lf 3539321) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12550791307) (lf 136350985551916) (lf 12550791307) (lf 12550791307)) (node (lf 1089990970752647314) (lf 909832137485139980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664576181) (lf 1098955282677465100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86321394720907) (lf 85771570872336) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864371) (lf 131956428636256) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555817037) (lf 129757338239012) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 8707854076080038838292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 810733704834072708) (lf 15033171992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11585104751533025091610) (lf 963869282075770932) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 7315693605) (lf 111063492804676) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 1062947375842623538) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489035404) (lf 94568469331996) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393151111) (lf 9150548944137946316878) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 666607516205088776) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522881) (lf 8707809069770579001418) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 94560953065496) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 119858847760436) (lf 15906218125) (lf 15906218125)) (node (lf 958485) (lf 81370236092436) (lf 958485) (lf 958485)) (node (lf 16712130791) (lf 8707908114877520871436) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 7084324422609508073488) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241755165) (lf 1004418176765280294) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609204256988) (lf 4563894308) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1677910037) (lf 819754091852234776) (lf 1677910037) (lf 1677910037)) (node (lf 35738221977629) (lf 864791189114060854) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 134148203995204) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 990893079265837112) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 8264916049926136627228) (lf 1564827) (lf 1564827)) (node (lf 1053962173398212802) (lf 1004379691844468744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 8707691939896383438856) (lf 16040943791) (lf 16040943791)) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 15033172003) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174817455) (lf 119859250413626) (lf 16174817455) (lf 16174817455)) (node (lf 794711) (lf 945860935041040404) (lf 794711) (lf 794711)) (node (lf 136905775554745) (lf 801722101559345172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956877) (lf 1008885487811264528) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 1135001672419475500) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 1099000916571226162) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 1062970465587003428) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 1008908577555300376) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 1008911876090331200) (lf 1581247) (lf 1581247)) (node (lf 16712016101) (lf 1098989367538212938) (lf 16712016101) (lf 16712016101)) (node (lf 3490079) (lf 129749620391996) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 8264979100320919928860) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 1004413776705437704) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 666609714691473420) (lf 16175194349) (lf 16175194349)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 8855446047466539712540) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107619411) (lf 860285394758287372) (lf 6107619411) (lf 6107619411)) (node (lf 16577880243) (lf 801717704049704972) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 1117015865977405536) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 131955220676686) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 14965768228) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 990873288056537108) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 1116978477548142616) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 7600896326860307644468) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 122608834625596) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 828760191998033970) (lf 17249050873) (lf 17249050873))) (node (node (lf 86322065875085) (lf 1008923970718318616) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 1080981565829988428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930605) (lf 1099008064269221996) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522869) (lf 1098989367538040900) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 128654538801290) (lf 11677564974) (lf 128654538801290) (lf 128654538801290)) (node (lf 958547) (lf 945832893937762316) (lf 958547) (lf 958547)) (node (lf 139104664461493) (lf 1044912086343778316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95118293049477) (lf 8264843985735028801552) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 138554572243056) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369947) (lf 860285396503117862) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 828753594659684388) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 810733704834072708) (lf 783720896249823256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078618) (lf 7896134304032744914996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906709733) (lf 115455096930372) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 9003056040948131495986) (lf 3326211) (lf 3326211))) (node (node (lf 221199) (lf 105563585773596) (lf 221199) (lf 221199)) (node (lf 15637995657) (lf 9150593980134220103758) (lf 15637995657) (lf 15637995657)) (node (lf 1135037413930598572) (lf 74770817515528) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3227973) (lf 8707908148962381332554) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 117660831105048) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 138550545711156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 1004400583371014164) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 81367887282196) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 6641611572038928285712) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573461) (lf 8264979109117012951084) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709890977949) (lf 1044940128051331110) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 129749620326436) (lf 1007735) (lf 1007735))) (node (node (lf 1677893641) (lf 927840484519739416) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311901) (lf 1116992771199696950) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 7748524324844804292664) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 7084360458003596869660) (lf 1826967) (lf 1826967)) (node (lf 51132458688581) (lf 105012487553032) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 945830694041911304) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408207))) (node (node (node (lf 1188963496839159814) (lf 98961147322420) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 131954281660588) (lf 138550948364346) (lf 131954281660588) (lf 131954281660588)) (node (lf 6510272537) (lf 1004423673115541524) (lf 6510272537) (lf 6510272537)) (node (lf 136905641238713) (lf 828743699860488212) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731940489) (lf 8265105194513416765456) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418967) (lf 9150548925446248644652) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843297) (lf 101161445654584) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 801731997700866086) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 963875879145439256) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 8265069192104676802624) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 1004423677276291154) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 1044946171204288572) (lf 3227941) (lf 3227941))) (node (node (lf 15101075617) (lf 7896071240443822080028) (lf 15101075617) (lf 15101075617)) (node (lf 16040714443) (lf 990896930509520904) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 8117234002149041668108) (lf 16175177961) (lf 16175177961)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 126456052375686) (lf 98967589650476) (lf 126456052375686) (lf 126456052375686)) (node (lf 102158438020456222074355730) (lf 105012756185100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 7453313345080875483148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143965709) (lf 9663873040) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376620331187) (lf 123159664394326) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 138003407790235) (lf 122608834625572) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 9002902902068126203924) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 12080021528) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 864790089602433076) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990851) (lf 127556167467068) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 909824986230259762) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682645) (lf 1008926169741606936) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736546106338197510) (lf 1080987063388209228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110016382146554406048989228) (lf 630578718649188360) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506491) (lf 1098993765584617540) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 136351119769646) (lf 33538124849165) (lf 33538124849165)) (node (lf 7852417093) (lf 1044940126306500620) (lf 7852417093) (lf 7852417093)) (node (lf 1117027414004498612) (lf 8117477196528920117260) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 774704907479523466) (lf 105562780467216) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538930286613) (lf 7084333445201925619756) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 105014501081126) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 1044932977064558628) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838921751) (lf 94563100622872) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 8043744285419708792884) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 122610311200836) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 945857082320977976) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572614215221262) (lf 119857237147676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 9298167937122211463254) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 801715505026449416) (lf 7584211047) (lf 7584211047)) (node (lf 3211591) (lf 8707908158857985982556) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 136352529055768) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 117659958689846) (lf 11745419407) (lf 11745419407)) (node (lf 118211661586583) (lf 122605479100436) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 945837291111481364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 7600869285471334072336) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319124) (lf 8043645201829859950636) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123160135155868) (lf 860288695843356722) (lf 123160135155868) (lf 123160135155868)) (node (lf 909407) (lf 120952453627940) (lf 909407) (lf 909407))) (node (node (lf 84626873552489231146975240) (lf 1080962874132037656) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570745373) (lf 8265006138411358617658) (lf 68723570745373) (lf 68723570745373)) (node (lf 1621357445551800420) (lf 945866978798223434) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375389) (lf 8707854095871248138296) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 8264952078723155656732) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688525) (lf 1004403881100640264) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 1098953083654209544) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195219))) (node (node (node (lf 1138699) (lf 963883583041880142) (lf 1138699) (lf 1138699)) (node (lf 131954281644176) (lf 119859653066816) (lf 131954281644176) (lf 131954281644176)) (node (lf 991257) (lf 1062930883168428052) (lf 991257) (lf 991257)) (node (lf 1153058410315284664) (lf 8707691946493453205524) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805715081) (lf 10469212184) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 9150666019036560490540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 945857083193573432) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1827007) (lf 828753595465138214) (lf 1827007) (lf 1827007))) (node (node (lf 1286173) (lf 1116998268757737496) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 9150548936441364922432) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726091) (lf 1062964968028889170) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 1098993765584617532) (lf 3162407) (lf 3162407))) (node (node (lf 10773132750418740527108) (lf 927827290380402716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16040714383) (lf 1062972116733624328) (lf 16040714383) (lf 16040714383)) (node (lf 1974509) (lf 828739301008506892) (lf 1974509) (lf 1974509)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 15772016813) (lf 11543347244) (lf 15772016813) (lf 15772016813)) (node (lf 133605361344659) (lf 76972189843468) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121131061) (lf 76970377838604) (lf 8121131061) (lf 8121131061))) (node (node (lf 81000834017446539126980612) (lf 79169937670160) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 123159932829786) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 120952655151140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 9002920916466635718676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3557007381) (lf 622616) (lf 3557007381) (lf 3557007381)) (node (lf 136352328261814) (lf 8265006135112823734324) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047258181) (lf 134148203995196) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 909824986230325298) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117288054694580748428) (lf 1117015860944044056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 1135039055815114828) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091627) (lf 8707493781512778776584) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 1062977062656868420) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 963877532305375248) (lf 9463472261) (lf 9463472261)) (node (lf 1351139264859242508) (lf 105565196386356) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 958557) (lf 1062972117002059788) (lf 958557) (lf 958557)) (node (lf 8121147447) (lf 8707809035685718540300) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 131951059927056) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864341) (lf 810742496027377708) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057741) (lf 909832139229970470) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975724) (lf 891813885987192868) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429642887) (lf 1008900880973791256) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 9298167918430513791028) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040927463) (lf 129755190755396) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 1098979471933276216) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 138548935098396) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 9150666047623862812768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 828737102790721544) (lf 16175194347) (lf 16175194347)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (node (lf 12953444525) (lf 138550679928886) (lf 12953444525) (lf 12953444525)) (node (lf 999917328870719638) (lf 891794096455729172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 747678906030800916) (lf 8121131065) (lf 8121131065))) (node (node (lf 1224988445433233416) (lf 8265006115321614434320) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 927836086473424940) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 97862910771250) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 990902974870536228) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 1116992771199516696) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 8265105217603160948794) (lf 532543) (lf 532543)) (node (lf 136905372803303) (lf 1044946177043005514) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 111055641018428) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 7084369465202851627036) (lf 6509830169) (lf 6509830169)) (node (lf 59928551661581) (lf 122604673859592) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723048) (lf 8707773004689676255240) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3473751))) (node (node (node (lf 10403029131) (lf 981902379597906006) (lf 10403029131) (lf 10403029131)) (node (lf 63225878470707) (lf 138551351017536) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 105014500835364) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 909808493555843092) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 819740897712504856) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813337) (lf 1008901980485681198) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 1062954527768805432) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 1062940778772791334) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 123151745384472) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 9298167925027583557696) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 1062970471157170268) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 1099005860212703292) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044026257412) (lf 7896134290838605381660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695889) (lf 860268902083624972) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 1044912086343516172) (lf 1990771) (lf 1990771)) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 9298086840443081441308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1974417) (lf 122604942032908) (lf 1974417) (lf 1974417)) (node (lf 16443662547) (lf 747674508521160716) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 1080983770423492698) (lf 1269899) (lf 1269899)) (node (lf 100617462112403) (lf 16643981388) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139091) (lf 122607894986788) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 1098959680723976212) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 963856087935844376) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 9297978767246163886132) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990885) (lf 12818350140) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 7748524314949199642662) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 1008919572671741976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 1117005965339246668) (lf 1630403) (lf 1630403)) (node (lf 62129722712141) (lf 1062977068226936936) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162419) (lf 990902974870536260) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 15772115119) (lf 138550008840236) (lf 15772115119) (lf 15772115119)) (node (lf 8929206034056095482002) (lf 909804096918732812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 909804095509397516) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95118293049483) (lf 6641530507245635469328) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538661834789) (lf 136354475212896) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057755) (lf 134153237332004) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 9003001981259928535060) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85771907383428) (lf 16107044888) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824091) (lf 1008905279020564532) (lf 12550824091) (lf 12550824091)) (node (lf 7852564549) (lf 111057050353732) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 1098976173398458418) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 95667980976156) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 8265123242996786741326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368016167084) (lf 8707529810309797806088) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3547567) (lf 9002956974950468698186) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 107214597963800) (lf 2617319431) (lf 2617319431)) (node (lf 15906218125) (lf 123157382692916) (lf 15906218125) (lf 15906218125)) (node (lf 7852499013) (lf 122605478903828) (lf 7852499013) (lf 7852499013)) (node (lf 16712130775) (lf 9003074034455920082956) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 774698305845559312) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 7084369473998944649260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369885) (lf 990896932522786854) (lf 8389369885) (lf 8389369885)) (node (lf 1056891) (lf 111055640952868) (lf 1056891) (lf 1056891))) (node (node (lf 18143619751945) (lf 837768490630152216) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311925) (lf 8265006136212335362102) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 134155384815684) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 1044936275599589432) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 9297933718055750565916) (lf 1826971) (lf 1826971)) (node (lf 981897982089117834) (lf 860268901815189512) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 74771354583048) (lf 16040911055) (lf 16040911055)) (lf 3342667))) (node (node (node (lf 9739988966106397196292) (lf 15033172035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953428113) (lf 123157785346106) (lf 12953428113) (lf 12953428113)) (node (lf 991319) (lf 945837291984273428) (lf 991319) (lf 991319)) (node (lf 136905775456441) (lf 8560090972305744085012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956873) (lf 1116971880478769168) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 8265069181109560524844) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 105015708975160) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 1062977062656868388) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 1135009369000722456) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 1080969471202000960) (lf 1564859) (lf 1564859)) (node (lf 16712081641) (lf 1099000918181838922) (lf 16712081641) (lf 16712081641)) (node (lf 3522847) (lf 134148203774012) (lf 3522847) (lf 3522847))) (node (node (lf 12953329821) (lf 9297996768450533867548) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339945998) (lf 945860934235734024) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 666609715228344332) (lf 16175194345) (lf 16175194345)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100067236438150) (lf 9150593952646429409308) (lf 100067236438150) (lf 100067236438150)) (node (lf 7718264915) (lf 1004400582834143244) (lf 7718264915) (lf 7718264915)) (node (lf 16846315731) (lf 9002812825677532119052) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559947) (lf 1117024662070427760) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213631667) (lf 136353267253326) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 12818350116) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1044916484390289428) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 1134992876326060056) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719541) (lf 7896044232040197341236) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892547) (lf 111057050353724) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 828760192534904882) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230805) (lf 1080981565829988376) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1117010363385823308) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 1099008059235991647) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424567) (lf 990907372917112900) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 128655344107658) (lf 113261375242286) (lf 128655344107658) (lf 128655344107658)) (node (lf 679957) (lf 1004418175020449804) (lf 679957) (lf 679957)) (node (lf 1135043461982863588) (lf 1062926485121695756) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6346382602072256233604) (lf 94567664025616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 138555109113976) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241869853) (lf 860288695038050342) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 828760191729549348) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 98966516703364) (lf 810742494416699416) (lf 98966516703364) (lf 98966516703364)) (node (lf 35738222026805) (lf 8265069185507607035956) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443580645) (lf 122609640030276) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 9003074055346641010738) (lf 3350935) (lf 3350935))) (node (node (lf 778267) (lf 10469605404) (lf 778267) (lf 778267)) (node (lf 1908873) (lf 8265123247394833252438) (lf 1908873) (lf 1908873)) (node (lf 1135039063399366828) (lf 74771354386440) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3293509) (lf 9003074068540780544074) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 119859854393368) (lf 10134560903) (lf 10134560903)) (node (lf 1433767) (lf 102266795671606) (lf 1433767) (lf 1433767)) (node (lf 5839151175) (lf 828743701672427540) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 81368424153108) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 6862999522521609830416) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 9297996777246626889772) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103053766813) (lf 1062954526560845862) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 134148203708452) (lf 1007727) (lf 1007727))) (node (node (lf 3825410069) (lf 963869282075574296) (lf 3825410069) (lf 3825410069)) (node (lf 33538661785629) (lf 864793388137316410) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870068535266164902) (lf 990900776048754758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 8117477220718175928376) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627507527822) (lf 810733699934355484) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710789) (lf 122604673597448) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 990866690986704904) (lf 1974385) (lf 1974385)) (lf 3457359))) (node (node (node (lf 1188963496839159812) (lf 1116999922186387510) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 131953073684624) (lf 12885524544) (lf 131953073684624) (lf 131953073684624)) (node (lf 8120885273) (lf 1044940126843371540) (lf 8120885273) (lf 8120885273)) (node (lf 141303956185273) (lf 7453313349478921994260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805715085) (lf 9150548910053085855760) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 8855446056262632734764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 122607895085112) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 8707664934791293583398) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 981890277923356696) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 9150512907644345892928) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 1044950575089516626) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 1062960569982206012) (lf 3260709) (lf 3260709))) (node (node (lf 303139) (lf 8265006121918684200988) (lf 303139) (lf 303139)) (node (lf 13893197967) (lf 990866691188293640) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 8707529812508821061644) (lf 16175177961) (lf 16175177961)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 100067101294636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605361377491) (lf 76972189777932) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 8117396131735627300876) (lf 2007157) (lf 2007157))) (node (node (lf 42334217707533) (lf 774698303697911824) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089971177462849682) (lf 131955757547606) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9224371956933029675210) (lf 111063492804644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 7748542319452104507412) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 12214255640) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532897460) (lf 7600923348458071916596) (lf 105565532897460) (lf 105565532897460)) (node (lf 1089999768121016514) (lf 129755190755388) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018081) (lf 1044932977064640562) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682637) (lf 1117012562409111576) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 1117015860944044108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824881924623630434348) (lf 630578719186059272) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3277117) (lf 1044956066809086020) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 138550143057966) (lf 59927477723173) (lf 59927477723173)) (node (lf 5570600981) (lf 1044912086343999500) (lf 5570600981) (lf 5570600981)) (node (lf 1135041812513980596) (lf 8560199054298754662412) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 774704907278172292) (lf 9664299024) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325524332597) (lf 6715425585324827770924) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510321741) (lf 91265841004582) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653533) (lf 1098976173398310948) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159251) (lf 927836086473162776) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504365) (lf 8265105214304626065460) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047274567) (lf 127556167467076) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 990893079265771576) (lf 3260681) (lf 3260681))) (node (node (lf 1319067) (lf 123155772080156) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 9150666042126304673878) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211023) (lf 8707664918298619166728) (lf 7584211023) (lf 7584211023)) (node (lf 3227975) (lf 9003074085033454960744) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 138551552344088) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 123157516910646) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164759) (lf 105013293121556) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 1044916484390027284) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 7896017190651223769104) (lf 13892968591) (lf 13892968591)) (node (lf 1098979476296319124) (lf 8265006130714777223212) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135030266232520860) (lf 1004403883919212594) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 127550328700964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 1116991671687872536) (lf 1946378259) (lf 1946378259)) (node (lf 95509714830349899919622172) (lf 9298023806540972556346) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1621361843598311524) (lf 1004418179181199434) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391773) (lf 9003002001051137835064) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 8855247889082935050268) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710733) (lf 105012487749640) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 909801896486141960) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342675))) (node (node (node (lf 1006739467) (lf 1080977173353726030) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 8120967193) (lf 1062972117538930708) (lf 8120967193) (lf 8120967193)) (node (lf 1121531563521933496) (lf 9002839851673342902292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187977) (lf 774704900767711256) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 9298276000423524368428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1004418177973239864) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 7748461264554416341030) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537051025429) (lf 1135012667535654936) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705568800) (lf 9150566950839874437184) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941739) (lf 1098993770618060882) (lf 1941739) (lf 1941739)) (node (lf 3309863) (lf 1044956066809086012) (lf 3309863) (lf 3309863))) (node (node (lf 10773348927599370608674) (lf 981870486714155036) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8781650092016033906830) (lf 1098983321566609416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 76969840771084) (lf 17248952553) (lf 17248952553)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 12550774923) (lf 117659287601196) (lf 12550774923) (lf 12550774923)) (node (lf 1089990970954113218) (lf 122604942295052) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389566517) (lf 909804095509331980) (lf 8389566517) (lf 8389566517))) (node (node (lf 81000834017453136398098442) (lf 963849490866044944) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 33538930286643) (lf 131956025983066) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956382669815962) (lf 127556167467044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 8117513229723985657876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83417800140907063963435012) (lf 13825064984) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136352328261812) (lf 9150449850652492824628) (lf 136352328261812) (lf 136352328261812)) (node (lf 7047258149) (lf 134155384815676) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 945853783786160178) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889489084564) (lf 1135030259721961496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13893165191) (lf 1135043453861691468) (lf 13893165191) (lf 13893165191)) (node (lf 139104127639725) (lf 9002641686692668473352) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440961) (lf 1099005860212703300) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 1116999919636250640) (lf 10000343173) (lf 10000343173)) (node (lf 1351139265865949196) (lf 12080218164) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 761877) (lf 1098983321835044876) (lf 761877) (lf 761877)) (node (lf 7986896983) (lf 9002956940865608237068) (lf 7986896983) (lf 7986896983))) (node (node (lf 1140973575) (lf 136349106503696) (lf 1140973575) (lf 1140973575)) (node (lf 33538661720085) (lf 7600869300864496861228) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555702301) (lf 909818390569893926) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975708) (lf 990893079265738788) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429905047) (lf 1116987273641295896) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860077) (lf 9298239976024551850036) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577798375) (lf 129749620613188) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 891813885987291192) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 6641602571436743295004) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 9298240000213807661152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 7453313342881852227592) (lf 16175194343) (lf 16175194343)) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468561) (lf 105565599039546) (lf 11745468561) (lf 11745468561)) (node (lf 1108007568553951382) (lf 1004411578487455764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 7305658332095684329492) (lf 8121032761) (lf 8121032761))) (node (node (lf 1224996691971784716) (lf 9150449830861283524624) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 963864884029259820) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 122607492431922) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 1062960569982205988) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 864793387331960856) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 9150566947541339553850) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 1062960575552520266) (lf 16712016103) (lf 16712016103)) (node (lf 3359007) (lf 115454224400444) (lf 3359007) (lf 3359007))) (node (node (lf 4362346513) (lf 7084387479601361141788) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468941) (lf 1004411577682149384) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200706664) (lf 8707854069482969071624) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3277145))) (node (node (node (lf 1155211) (lf 1008923977362178134) (lf 1155211) (lf 1155211)) (node (lf 92487031319406406334308386) (lf 13825065036) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 104576584825608357357961290) (lf 122606686879780) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615731) (lf 945837291111677972) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570453523) (lf 837755296490422296) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 9150512897748741242926) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 1062950674377728056) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 891803990382641190) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 131948912148504) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 9298239982621621616704) (lf 565315) (lf 565315)) (node (lf 2056427) (lf 1062970465587028060) (lf 2056427) (lf 2056427)) (node (lf 3408175) (lf 909835981346619460) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 8043708243428550230044) (lf 1368103) (lf 1368103)) (node (lf 16175079631) (lf 666609717040283660) (lf 16175079631) (lf 16175079631)) (node (lf 7852679219) (lf 1062926485121433612) (lf 7852679219) (lf 7852679219)) (lf 3342691))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 8265105201110486532124) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131956429406352) (lf 747674510333100044) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662515) (lf 8707610877302113878028) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 1117012567442522202) (lf 13624369291) (lf 13624369291)) (node (lf 133602945179827) (lf 16912449612) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510733439131) (lf 12818284580) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 909808493555908628) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 981870486713761816) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 7084387492795500675124) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876163) (lf 6375899196) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 8707755006783841157158) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663780156267462668) (lf 1117005965339246616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 1135020364117164108) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 1099005860212703327) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326259) (lf 1044946171204288580) (lf 3326259) (lf 3326259)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 102266259734666) (lf 98967723868206) (lf 102266259734666) (lf 102266259734666)) (node (lf 761939) (lf 1004413776973873164) (lf 761939) (lf 761939)) (node (lf 139104933028021) (lf 945832893065232396) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86321394720901) (lf 7084252365015470014480) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661834773) (lf 138553498501216) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 134148203995172) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 9003056024455457079316) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 98966516703378) (lf 16643981336) (lf 98966516703378) (lf 98966516703378)) (node (lf 16845856947) (lf 1080962874132234292) (lf 16845856947) (lf 16845856947)) (node (lf 7852564517) (lf 122609103093828) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 9002902918560800620594) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 98966515908636) (lf 270351) (lf 270351)) (node (lf 1908935) (lf 8855419053356566134862) (lf 1908935) (lf 1908935)) (node (lf 1080994218402152620) (lf 9002677715489687502856) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3178821) (lf 8560280153176907939914) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 13086851096) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (node (lf 6241689621) (lf 860278798225293332) (lf 6241689621) (lf 6241689621)) (node (lf 16712130743) (lf 801722100888141844) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 8264916043329066860560) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 9150404810258172526636) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718491165) (lf 990883183862710310) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 115454224334884) (lf 1056879) (lf 1056879))) (node (node (lf 2214797333) (lf 864790088797028376) (lf 2214797333) (lf 2214797333)) (node (lf 35738221912093) (lf 9150449851752004452406) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781959) (lf 909835982755938374) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 1062950674377506872) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 6715425576528734748700) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 666607518017028104) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 891787497708158984) (lf 16040911023) (lf 16040911023)) (lf 3391821))) (node (node (node (lf 1188959098322862084) (lf 810742495423397932) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174817453) (lf 131953878499386) (lf 16174817453) (lf 16174817453)) (node (lf 712729) (lf 1004418175557320724) (lf 712729) (lf 712729)) (node (lf 141303956283625) (lf 9002812830075578630164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187983) (lf 7896134284241535614992) (lf 1187983) (lf 1187983)) (node (lf 101717107859607) (lf 9150512896649229615148) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 122607895019576) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 1099005860212703268) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 105558217064472) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 1116998268757835840) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 990907379560972370) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178789) (lf 1044943972181000252) (lf 3178789) (lf 3178789))) (node (node (lf 15100813469) (lf 864776895462899740) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339913230) (lf 945830694914506760) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 7453151215494289850380) (lf 16175194345) (lf 16175194345)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 126456052433063) (lf 9298167905236374257692) (lf 126456052433063) (lf 126456052433063)) (node (lf 6107586579) (lf 860288693293219852) (lf 6107586579) (lf 6107586579)) (node (lf 16846315699) (lf 828739301277106188) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559941) (lf 1135043458626453624) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 138552290541646) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 6375899172) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1062930883168206868) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 11543085080) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 8264979113515059462196) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990891) (lf 122609640030268) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 9002839868166017318962) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572230797) (lf 1117010363385823256) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 1008926169741606988) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792233005) (lf 630578717038575624) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359035) (lf 1044950569250865220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 128655344124042) (lf 123156980039726) (lf 128655344124042) (lf 128655344124042)) (node (lf 6241804357) (lf 990896930777956364) (lf 6241804357) (lf 6241804357)) (node (lf 9298276040563618513076) (lf 1098955282677530636) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 702640716170477700) (lf 98965710602256) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412501) (lf 6641611587432091074604) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605901) (lf 105014501015590) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180253) (lf 97860561813540) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237015) (lf 819749693805658136) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 8855364995867386429492) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443613413) (lf 120959097602116) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 101159633649720) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 113260167282716) (lf 188431) (lf 188431)) (node (lf 15570878600) (lf 8855446079352376918102) (lf 15570878600) (lf 15570878600)) (node (lf 1957999) (lf 1062924286098178056) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 9003002015344788996178) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 123158389325848) (lf 11208302727) (lf 11208302727)) (node (lf 1433743) (lf 105565330604086) (lf 1433743) (lf 1433743)) (node (lf 103367511432038389123694614) (lf 1004403881905946644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 891794094777729044) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 7084360451406527102992) (lf 13892706443) (lf 13892706443)) (node (lf 101167217918100) (lf 864785691555921964) (lf 101167217918100) (lf 101167217918100)) (node (lf 139103322218653) (lf 1098983323579875366) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 111055641018404) (lf 1007711) (lf 1007711))) (node (node (lf 3825475609) (lf 981883680853491736) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810925) (lf 7600923351756606799930) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908841) (lf 1004423676470984774) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 8707773031077955321912) (lf 3293461) (lf 3293461))) (node (node (lf 2214830105) (lf 7600869292068403839004) (lf 2214830105) (lf 2214830105)) (node (lf 42336231399437) (lf 1004393985495842824) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 1044909887320457224) (lf 62129856946281) (lf 62129856946281)) (lf 3490127))) (node (node (node (lf 9731907719) (lf 117660831105100) (lf 9731907719) (lf 9731907719)) (node (lf 1080969475363537040) (lf 113262583201856) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 991329) (lf 1044916484390510612) (lf 991329) (lf 991329)) (node (lf 1153058410315284712) (lf 7748461254658811691028) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805715085) (lf 8265123208911926280208) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 9150593961442522431532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 909832140437930040) (lf 17248821469) (lf 17248821469)) (node (lf 1958111) (lf 9002812839971183280166) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 1008911876090232856) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 9298086860234290741312) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040960235) (lf 1044950569250971730) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 1098989367538040892) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 9150449837458353291292) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 1062954524547579912) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 9002677717688710758412) (lf 17248952557) (lf 17248952557)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 12550791341) (lf 102266124582956) (lf 12550791341) (lf 12550791341)) (node (lf 120410953375891) (lf 122604942229516) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389566579) (lf 8560117989505461846028) (lf 8389566579) (lf 8389566579))) (node (node (lf 42334217805837) (lf 810727101253746704) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089973376486105234) (lf 136353804124246) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8191345281055680184474) (lf 115461539381284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 8560199058696801173524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946361877) (lf 12482723864) (lf 1946361877) (lf 1946361877)) (node (lf 1116998273120780468) (lf 7896071253637961613364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315726437) (lf 129749620613180) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 1098976173398392882) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572181645) (lf 1135026961187029016) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 1135030259721961548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016824868412175078228012) (lf 7453115184498247565320) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3350935) (lf 1062970465587003460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 100067638165556) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852417045) (lf 1062954524816015372) (lf 7852417045) (lf 7852417045)) (node (lf 1135043461982748852) (lf 8707773006888699510796) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 774704907479523460) (lf 117657408552976) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 31339638464533) (lf 6862999537914772619308) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402717) (lf 122606687125542) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 101159096746020) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642899) (lf 963864884028997656) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 8855419039062914973748) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274535) (lf 127550328922180) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 1044936275599523896) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 131951865233436) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 8855446081551400173658) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 9002812823478508863496) (lf 7584210991) (lf 7584210991)) (lf 3293511))) (node (node (node (lf 11208417415) (lf 963877533110681628) (lf 11208417415) (lf 11208417415)) (node (lf 16040452239) (lf 131953610063926) (lf 16040452239) (lf 16040452239)) (node (lf 135804116066455) (lf 81370236354580) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 1062930883167944724) (lf 8121131113) (lf 8121131113))) (node (node (lf 7600842263877932630150) (lf 8043591143241168617488) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134152566751380) (lf 9150449846254446313516) (lf 134152566751380) (lf 134152566751380)) (node (lf 138553297944732) (lf 122607492366386) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 129749620391972) (lf 2105595) (lf 2105595))) (node (node (lf 1946378251) (lf 1135006070465789976) (lf 1946378251) (lf 1946378251)) (node (lf 95509714816837451367415836) (lf 1008908577555447866) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1621361844068098150) (lf 990902975072010314) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473693) (lf 8707908139066776682552) (lf 3473693) (lf 3473693))) (node (node (lf 2214797329) (lf 9297969746852769595420) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468997) (lf 122604673794056) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657386792662171752) (lf 1044909887320522760) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359063))) (node (node (node (lf 5033271307) (lf 1117005970372755534) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 131954281152576) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248956272664) (lf 1098983322371915796) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1153058410315186360) (lf 81368424349716) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319057) (lf 783712100156669976) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 7084360467899201519662) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 990893079467360312) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 8707691956389057855526) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537051025421) (lf 113254932774936) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526433) (lf 8855446067257749012544) (lf 12953526433) (lf 12953526433)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 1062970465587003452) (lf 3326247) (lf 3326247))) (node (node (lf 10773348923200854310916) (lf 1008892084881031196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1843407) (lf 1098953083654496264) (lf 1843407) (lf 1843407)) (node (lf 1974505) (lf 76970377641996) (lf 1974505) (lf 1974505)) (lf 3162467)))) (node (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 15772115117) (lf 123156845821996) (lf 15772115117) (lf 15772115117)) (node (lf 981902380672499858) (lf 891789698409218060) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 1044912086343712780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000834017453136196747268) (lf 1008885487810838544) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638579237) (lf 136354072559706) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 129755190755364) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 8707809040083765051412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516339626131) (lf 14362001432) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 9298023803242437673012) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 108858027065412) (lf 7852630117) (lf 7852630117)) (node (lf 9482761497348356702400) (lf 990889780730953778) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 990879889489084556) (lf 1117024657037197336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503909063) (lf 8043744299713359953998) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091621) (lf 666607514057605128) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473729) (lf 1099008059235991620) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 85764256006168) (lf 10000375941) (lf 10000375941)) (node (lf 1417357) (lf 113261777895476) (lf 1417357) (lf 1417357)) (node (lf 958533) (lf 1098955282677751820) (lf 958533) (lf 958533)) (node (lf 7986798647) (lf 8560280119092047478796) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154255887) (lf 138548129792016) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299813) (lf 8264952087519248678956) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 945860936248999974) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910172) (lf 1062950674377408548) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 963870385950048390) (lf 1135001672419213336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860061) (lf 7084387493895012302902) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 129757338239044) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 909828284765208632) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 6862963500321660567580) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 9298276037806919712880) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 7748461248061741924360) (lf 16175194287) (lf 16175194287)) (lf 3244363))) (node (node (node (lf 1122313) (lf 622627) (lf 1122313) (lf 1122313)) (node (lf 16174669997) (lf 12482871354) (lf 16174669997) (lf 16174669997)) (node (lf 1108007568553853078) (lf 909808494965243924) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 9002758786880050085908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784712) (lf 927820693310636048) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 1008900880974053420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 1062972119552196658) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 1098993765584617508) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 963872580610506776) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 9150593969139103825978) (lf 516151) (lf 516151)) (node (lf 136905372803301) (lf 1062960569982378058) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408159) (lf 120952453627964) (lf 3408159) (lf 3408159))) (node (node (lf 6509830161) (lf 837755297698627612) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285601153036) (lf 909832137216704520) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192107241) (lf 666609713080860684) (lf 132507192107241) (lf 132507192107241)) (lf 3342681))) (node (node (node (lf 13624254603) (lf 1080981571400237142) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 14362001484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961242) (lf 105015306240036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 990873288056471572) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 864776894657298456) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 7084369478396991160372) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 1062972119954849848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 1044926379994939430) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 136347495530520) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 963883575726948428) (lf 581699) (lf 581699)) (node (lf 1925323) (lf 1098999268176199772) (lf 1925323) (lf 1925323)) (node (lf 3440943) (lf 1044943972181000260) (lf 3440943) (lf 3440943))) (node (node (lf 30239724199943) (lf 8265069172313467502620) (lf 30239724199943) (lf 30239724199943)) (node (lf 15101190289) (lf 1004384090159480844) (lf 15101190289) (lf 15101190289)) (node (lf 7718199347) (lf 6567788564747913576460) (lf 7718199347) (lf 7718199347)) (lf 3178857))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 8265123215508996046876) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 1004393985764278284) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 801717703512834060) (lf 16577880275) (lf 16577880275))) (node (node (lf 1663115) (lf 1135026965952036954) (lf 1663115) (lf 1663115)) (node (lf 133603213615283) (lf 123159127523406) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139083) (lf 6375833636) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 945837291111743508) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 1008892084880637976) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 837768491838160948) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925351) (lf 14965833788) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 8707854085975643488294) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736230924) (lf 1135020364117164056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 1008923970718318668) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 1099005867393450088) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424565) (lf 1062960569982206020) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 128655344124076) (lf 105564793733166) (lf 128655344124076) (lf 128655344124076)) (node (lf 680005) (lf 945860934504169484) (lf 680005) (lf 680005)) (node (lf 136905641205941) (lf 990868890010025996) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 95118293082253) (lf 7600761199080276983824) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299827) (lf 136355548954736) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241869901) (lf 134155384815652) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792886373586534460) (lf 9003074038853966594068) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 98966046916740) (lf 16912449560) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001260109979) (lf 1135006070465986612) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 115461539381316) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 9002920932959310135346) (lf 3318163) (lf 3318163))) (node (node (lf 778273) (lf 102265050841116) (lf 778273) (lf 778273)) (node (lf 1630345) (lf 9298140911126400680014) (lf 1630345) (lf 1630345)) (node (lf 1135039063399415980) (lf 828737101985251336) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3195205) (lf 8707854105766852788298) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 113262784528408) (lf 4765048839) (lf 4765048839)) (node (lf 1360147564766552078) (lf 136351522422836) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 7852302357) (lf 1004393986301149204) (lf 7852302357) (lf 7852302357)) (node (lf 16577880279) (lf 828743699055018004) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 9150359758868735950864) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025331) (lf 7084387488397454164012) (lf 134702591025331) (lf 134702591025331)) (node (lf 139103322218715) (lf 1004423674323501094) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 127550328635428) (lf 1056863) (lf 1056863))) (node (node (lf 31337759285257) (lf 98961147199512) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311917) (lf 1008906378532192310) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781927) (lf 945864779774967878) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 1098979471933341752) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 6862999529118679597084) (lf 1564823) (lf 1564823)) (node (lf 1053962173196812426) (lf 1004384089891045384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 909801896486076424) (lf 16040714415) (lf 16040714415)) (lf 3359055))) (node (node (node (lf 1188963496369373188) (lf 98961147199523) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 105564794618000) (lf 136351925076026) (lf 105564794618000) (lf 105564794618000)) (node (lf 8120967255) (lf 990873288258060308) (lf 8120967255) (lf 8120967255)) (node (lf 141303956283577) (lf 828743699323617300) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731940489) (lf 8265069165716397735952) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 8265105209906579554348) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827023) (lf 105015709040696) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 1099008059235991588) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 927847081589604376) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1135012667535753280) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 990907373118521426) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 990902974870536252) (lf 3195173) (lf 3195173))) (node (node (lf 12953329809) (lf 7600923335263932383260) (lf 12953329809) (lf 12953329809)) (node (lf 13893198023) (lf 1004418174752014344) (lf 13893198023) (lf 13893198023)) (node (lf 1974511) (lf 7748299120674179547148) (lf 1974511) (lf 1974511)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 126455515504774) (lf 95669054717996) (lf 126455515504774) (lf 126455515504774)) (node (lf 7718199315) (lf 1004403881369075724) (lf 7718199315) (lf 7718199315)) (node (lf 16309182643) (lf 828739301813977100) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 702640708586242064) (lf 24740957921293) (lf 24740957921293)) (node (lf 837769598330101906) (lf 119861129461846) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 138003407855771) (lf 14965833764) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 1098959680724041748) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 11677319192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 9297996781644673400884) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925315) (lf 120952655151164) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 97861098766386) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521223348365) (lf 1135024762163740696) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 1135026961187029068) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110016824881924623630630956) (lf 6789032397843495747592) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 1062964968028782660) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 7852499027) (lf 990868890211549196) (lf 7852499027) (lf 7852499027)) (node (lf 1135043461982863540) (lf 7748542315054057996300) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 774698310208405636) (lf 102264245534736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538930286629) (lf 6715398563727063498796) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398229021) (lf 122606687060006) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719085) (lf 97861098684452) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691192343) (lf 864785690750451736) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 9298086853637220974644) (lf 35738222026781) (lf 35738222026781)) (node (lf 134156258181349) (lf 120952655151172) (lf 134156258181349) (lf 134156258181349)) (node (lf 3211529) (lf 909828284765143096) (lf 3211529) (lf 3211529))) (node (node (lf 778255) (lf 117658213859356) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 9150593984532266614870) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 6789203534629336137736) (lf 7584211051) (lf 7584211051)) (node (lf 3162439) (lf 9003074072938827055186) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 131954482479128) (lf 13355786375) (lf 13355786375)) (node (lf 1958063) (lf 12214435894) (lf 1958063) (lf 1958063)) (node (lf 135804116164807) (lf 81370236289044) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 909808493555646484) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 810727102864588816) (lf 11745222791) (lf 11745222791)) (node (lf 134152768102578) (lf 7896071249239915102252) (lf 134152768102578) (lf 134152768102578)) (node (lf 138553499295962) (lf 1099000915765919782) (lf 138553499295962) (lf 138553499295962)) (node (lf 974959) (lf 115454224400420) (lf 974959) (lf 974959))) (node (node (lf 3825410057) (lf 1008905279020367896) (lf 3825410057) (lf 3825410057)) (node (lf 68723570810909) (lf 7896071256936496496698) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860044900) (lf 1099000917913403462) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408153) (lf 8117513249515194957880) (lf 3408153) (lf 3408153))) (node (node (lf 2214830097) (lf 7896017197248293535772) (lf 2214830097) (lf 2214830097)) (node (lf 59929625469003) (lf 1004400582565707784) (lf 59929625469003) (lf 59929625469003)) (node (lf 70926084186217) (lf 1062924286098374664) (lf 70926084186217) (lf 70926084186217)) (lf 3539279))) (node (node (node (lf 79174032212100) (lf 136352529055820) (lf 79174032212100) (lf 79174032212100)) (node (lf 131954281660560) (lf 117660629778496) (lf 131954281660560) (lf 131954281660560)) (node (lf 794649) (lf 1044957719029415956) (lf 794649) (lf 794649)) (node (lf 9445854497302812360888) (lf 8117396136133673811988) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187981) (lf 9150593946049359642640) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925142) (lf 9298167914032467279916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304993) (lf 909828286174543928) (lf 15101304993) (lf 15101304993)) (node (lf 1958079) (lf 828753594928267302) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 1080969471201902616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 8265105220901695832128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 1044957723190165586) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 1044950569250865212) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 9298023790048298139676) (lf 417827) (lf 417827)) (node (lf 13893165199) (lf 1062924286098661384) (lf 13893165199) (lf 13893165199)) (node (lf 17248952557) (lf 747674506507878412) (lf 17248952557) (lf 17248952557)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 11745468555) (lf 105564659515436) (lf 11745468555) (lf 11745468555)) (node (lf 133605092909203) (lf 105012756250636) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389599349) (lf 8707691942095406694412) (lf 8389599349) (lf 8389599349))) (node (node (lf 80999653353768227677749252) (lf 864770297587499024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1089973376620322962) (lf 138552827412566) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675162) (lf 122609640030244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8707773011286746021908) (lf 2072701) (lf 2072701))) (node (node (lf 3556974613) (lf 12885426200) (lf 3556974613) (lf 3556974613)) (node (lf 136351858475188) (lf 8043645206227906461748) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852597349) (lf 129757338239036) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 891810587452407858) (lf 17248952545) (lf 17248952545))) (node (node (lf 720662262378037388) (lf 1080987063388209176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14430101703) (lf 1117024657037197388) (lf 14430101703) (lf 14430101703)) (node (lf 110016824881924623227781164) (lf 7748263089678137262088) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3375425) (lf 1098999263142838340) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 107212047581200) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723149) (lf 102266661453876) (lf 59927477723149) (lf 59927477723149)) (node (lf 761925) (lf 1062926485121916940) (lf 761925) (lf 761925)) (node (lf 2023543) (lf 9002920912068589207564) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 7084360466799689891884) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321693) (lf 1004411579695415334) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131228) (lf 101159633616932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282159239) (lf 981879282806915096) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 8855446060660679245876) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 127558314950724) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 1062950674377441336) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 136349911810076) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 9150593986731289870426) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 828737102253850632) (lf 7449731119) (lf 7449731119)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 1116999920441557020) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 136351656640566) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 122605479165972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 1098959680723779604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 8264979093723850162192) (lf 1187857) (lf 1187857)) (node (lf 134152768102548) (lf 9298023798844391161900) (lf 134152768102548) (lf 134152768102548)) (node (lf 138553499295900) (lf 105015306387506) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105591) (lf 134148203773988) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 864791188308672536) (lf 3959660571) (lf 3959660571)) (node (lf 95509714830349899516968988) (lf 1135009369000869946) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1621361844068098148) (lf 1004423676739420234) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490077) (lf 9003074058645175894072) (lf 3490077) (lf 3490077))) (node (node (lf 4362346521) (lf 6863008536317934354460) (lf 4362346521) (lf 4362346521)) (node (lf 51132458639373) (lf 74773166587912) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723052) (lf 1062924286098440200) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3424599))) (node (node (node (lf 9597722763) (lf 1135020368882270286) (lf 9597722763) (lf 9597722763)) (node (lf 32439284424723) (lf 136352327729216) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794139) (lf 1099000914557960212) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968632) (lf 891794094777925652) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3422724115) (lf 810733698323546136) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 963865983540887598) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 1044940129259290680) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 1044926379994873894) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 117653516156952) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248559289) (lf 9150593972437638709312) (lf 17248559289) (lf 17248559289)) (node (lf 1958123) (lf 1044956066809110620) (lf 1958123) (lf 1958123)) (node (lf 3391789) (lf 1062977062656868412) (lf 3391789) (lf 3391789))) (node (node (lf 10773348927598900822020) (lf 1134992876326453276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1974479) (lf 1099000913752653832) (lf 1974479) (lf 1974479)) (node (lf 2105585) (lf 909804095509135372) (lf 2105585) (lf 2105585)) (lf 3195235)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 15772000395) (lf 131952938975276) (lf 15772000395) (lf 15772000395)) (node (lf 1089988771729391762) (lf 1004411577950584844) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641320629) (lf 1062926485121630220) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 81000834017453136398098436) (lf 1116971880478343184) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638579221) (lf 138553095848026) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510321755) (lf 129749620613156) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658419772) (lf 9002956945263654748180) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99516339626117) (lf 14630469656) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550665754) (lf 927840484519936052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 122608834625604) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 1044932977064706098) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 1135043453861691416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036103) (lf 8265105228598277226574) (lf 14430036103) (lf 14430036103)) (node (lf 139104127590573) (lf 666607515668217864) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506497) (lf 8707773038774536716358) (lf 3506497) (lf 3506497)))) (node (node (node (lf 81373256810629) (lf 107212852920344) (lf 81373256810629) (lf 81373256810629)) (node (lf 1941677) (lf 117659824472116) (lf 1941677) (lf 1941677)) (node (lf 565269) (lf 105013292859412) (lf 565269) (lf 565269)) (node (lf 16712130803) (lf 8707854071681992327180) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 6641602564839673528336) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299797) (lf 8855247897879028072492) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369933) (lf 945847187588923430) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703836) (lf 1098979471933243428) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 13745439023113) (lf 927837185984806936) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221977645) (lf 9297996782744185028662) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638257831) (lf 134153237332036) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 945857082321043512) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 7084324429206577840156) (lf 1269903) (lf 1269903)) (node (lf 120410416439435) (lf 630578720997998600) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 8117396129536604045320) (lf 16040943823) (lf 16040943823)) (lf 3260747))) (node (node (node (lf 13745036271623) (lf 622659) (lf 13745036271623) (lf 13745036271623)) (node (lf 12953444497) (lf 113262180548666) (lf 12953444497) (lf 12953444497)) (node (lf 9076798001593970114710) (lf 1004413777510744084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 6789203541226405904404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971768328) (lf 963849490866470928) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107957927) (lf 1116987273641558060) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 1098983324385181746) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 1044956066809085988) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 981886979388424216) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 963875879145537600) (lf 516143) (lf 516143)) (node (lf 16175145189) (lf 1062972121162809418) (lf 16175145189) (lf 16175145189)) (node (lf 3473695) (lf 127550328700988) (lf 3473695) (lf 3473695))) (node (node (lf 6510092321) (lf 7896044218846057807900) (lf 6510092321) (lf 6510092321)) (node (lf 12249124504285601103884) (lf 909801897895477256) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194349) (lf 6789068428839538032652) (lf 16175194349) (lf 16175194349)) (lf 3359067))) (node (node (node (lf 1171595) (lf 1117010368419266646) (lf 1171595) (lf 1171595)) (node (lf 92487031319405306755432466) (lf 15033172044) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 122607492284452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1044916484390223892) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 85767007469592) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 7896026217641687826484) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1098979471933562936) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 1062940778772856870) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 138546787221528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 981897974504865868) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1098999263142862940) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 1062958370958917700) (lf 3457327) (lf 3457327))) (node (node (lf 56628540203047) (lf 8855364982673246896156) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974497) (lf 105012755988492) (lf 1974497) (lf 1974497)) (node (lf 16577896691) (lf 6789149493632830849036) (lf 16577896691) (lf 16577896691)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p27169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef239dc81b0e751fd641187f48e3f208c38f46d390661b4a3fcc8350da51fde41786d289fb1fdc27e47f58fea13f23b1c7fb09f91d863fc84fc83631d840d8475f8ebe06c23adc76303611ca63ad81b080171ca400547258e4a002a38fc71f00150d6e0f5851d20190c861ad832088fb136c23e444d89ba11321f2c4df07c90ed61bf83b487730dfc1dc43b386fe0eca74dc43f1d3504ae271812a86f30d841bc4e3186c638c2830c38720c142360ee9048a1171c1c80c5035870a40d281ec60f207940861c29020a00f1484803431f86b60c7a816c3852059404e1be901287e7139c1f9449389c6124a1e1c38507850f061c283c085db0d9417642f186ca0bc2179c36505e5106e1c3841a88470e1c211441d870e107222fc4e508bd1176272845c88b7139422d42eb86ca0baa177c36505dd0e8e1c183a2878b0e141e243c7870a0f1a210c3870841115e272845688b3139422c44f189c213c224dc4e30935125e2718496892b138c24a449989c61262067c383019d41661c390589feb13947fa4ff986ca3fe2844c03b20ba04823aec75d0361421e29585650a1218b23c5c81f0f1542160b08196a1070934840c07f045141fe2cc859d0a2504ae0b5812a819f01642a483a28197033c0658020a0fb10a4220843d1d0d41ee34384cb0d75107e1c3841ea0f30744197907782ae060283ac1d30fe606043acc7a30eb12626238846d08c62622839c5bb0b72144a40ec81f103941c6838891705fe244a838c30906022932837c0a7033d41b629f8564a0d7013401d806e9c6f0f2c1ec8e36a0d33a3c2158f90a0cf1b5c36f86b6883f183c20f4a5794ae2492832c15f0146065a20fc10d083d418e1c2857d0a253fb601e823d1fd90ca61b1832894af29dc17e8a56a0c3040c210505f8076048c82ec01700dd416e0268210a0b3138c272841a8a87151c2a186f284fb07bc13e4e35870e040c20f4e318d120ca21bcc70f06f1389e1c3841e9003200439ac7e50e69388e29f820c849302f41244b1b82c20672580c57d010e08aa57ec5190aa517162e285c10a25254e1d683ed074525064a089531c4e0f2c71f49539282254c1e48e2a92a70f3c4a0ce351c620f5471142fb85f625044a98afd06122c024a9c2fd06022c6a4a0c2fb12a6250417f8944a0af1b7c36a86749f2b0f441e68f948f571f943d5474d8fca1d3282ac5f30bca1bca7e8c5491fa1414e1b0871b03d20de2828c70f0d79413e2da835f017a091a826c8271052203a1b8c6f906b2077c1a38370a0971bec1b7504989b21c0c27546c1814e028c36080510041411e28e86990b29411605a87090de5410e331866b0de51e0e4118782a08341042c4858b1729410656e858715dd40fe81f85250a423e7281fced50a3a3b5a81ec10d084540ee39787a6a0330d6480c503980560e2281bc38300a6034c1d1503580fa0f0a819c4e50b5600840ae81caa0631e5c3bcc8310ef140be3f4875390521d4a05ac6850d06144a058c0b1001e02d2816c07d078940ae1b08378a05314ac3348564a04f06a406d50258d0e132c35e502382b211fa810c07d078d407e26586bea03b14a42b885a4a03713640ef901909d61e7c3f7c7f10fdd40660ef8372863f1a040ad831ea02f138c1b186930de50686307810d0525067e0cf81b30341405628d81f6a02714dc0238392a02307d4807c065104b1d9c397c8250e5d403615e823303f1402e12280d704d519de34486f28ce719dc36b8672a013201c3b4500783d600bc11a81f89fff00e47ff500581e601ba801c0e900dd40060558189031e072a7ffc0e9015d3ff61c485950f52201e40d88069ff7172c1354ff98c9e04ec17747b98f72208c3d24ff7832a048a7fac64f0276116a3a5c76b10161d2a7f9c7b910461ce27f8c65f0cca1bca095c687092d0496095801102493fb603d80aa8b2f0e147f645938b2e13d42c94fef9fd604827f6c57d010e0f127f5c0ff01fa072a3ffc2430ee91dc63ff87709fc3035c7f58fe09f73139c2e383f28d8306240c780a3039603f47dc46bf8d7e1b543604feb847a3faa7dcc0ad004206240c78fb89f9b0b247e64feb80461dd603d80ae8e571cac3ba47b58fca1ed27f4c24b04d51ebe41187b88e431c843d74fe78202049a3ffc8230ff91c9e3da85530e4e2002391c7230ffd3f9608181229fc7006c09147b18e461ec27f0c02b00523f7e0128df49fbb1bdc2ec4fdb820204a23e0c7270f813f6641187709faf14d42a94fd581be3f4e3f68745902a1d122d5c135027200822d3c5ab0a02169a099c137026600827e8c05904212d161ac837092b301fc126822c92af0b1431ac101052518be31a85030c5d0bee4ac8b45060e0bec4ab4b4592b22d1417c897092b30c1417b830312b12636237846d08c226327e7c425086e3cfa7e6c1011f9718141494fc9836a06f40ce4fc79f8e3d041e68f4a9f8f0f441eb8f3c9f8b25f45c9846917153f0e7e18f4d07b23cf27e1c3d3079a3d127e0c3d91eb13efe36e86db031606440e54fbd836e06fc0ce41f583d607d2755ceab1f7e3ef2703ce071be60aac7104fbf9f7e3b2c14e8f149d573aac159829b055e3aca7dfc2a1056e3ab27decfbd1d573efc15382bd1d553efe75f82a31e193ef675a8f0905563ce27ddc0511f7301540e54fb7807a04a274dc427086e3a6a7dac1df06dd) (q (ReplayFast.packedGroup 6 0x46362f585a6995b4634656519d8c0618aa8cdc36306ca4666086860f052d465e2b885a0a32b17ac1345193a30a02628c6cc79045e08cc8c6519186ce0d848be518f86c60d9c8b94ac595aa0bf4562518d9996462e1b1836721ad46263028290a30f0cbc58751858e761da28c1c1951f6d46064e489c7066227528bac655148d45ce03d8224a2e314cc0228392995714cc57e4ca986ca32ac8b98ca922e228d28b9cc7906ca0d848b98cab06ca28d2655c36506c20c4c8ba836122f232aa8bfc36706c203cc8bec5f504dd45ee3019060a2f3244417e8a38a2ef0d941b08312a2e70a748b95175a2e232a463c82a3195945ce1898caaa2e30d8c1b28291227218146228ccd058231e28b7c36506ce45b6026820aa2d716d42eb50bf8e0a076c85f5169a19e07d2899c41708bd182630686088d4719fc35141838122073c0c150f18ae6168286cc0c121e1128e251867d0df2074c86c834f2265459e0f0819ca2cb019c8b1c82503ed45860b68693092d457e38986708187030c0628020a2bb1c4c8ab515ba13e0dca8acc64d05e5455e0f284f0a177131485d51558ede1d8a8a9c9270b12248a81cd0390d4d42ee19e90baa2a304cc010828305dd3ece2d985d68c7318e4180865c95d73ecc8208aea9f6741045dd858d17213d5e7ab8f550cb23eca7abc6550cb63d5a8a7c13b08bd3e9e0ae81969f07250440a8f8307b23e9a8a6c4731f89041e085810703952bce2c5858715e525fe4bf84b9097a23fa4bfc97f0976242a8a5c19d1636057c115436f83ae0d0c37d830306dd45261b181610395449e8938388a06340c4123514782c238c28a2c6050c61450e3bc879706e545060e786f7012244327fec1cf0e8e1d5c7fe513f817e073c86c8fd39fa6036a887c70303ba443a89ec043040944ee0e990d8863f09d418f47898f1220b289cc101051d44de09d845ca26b12d48525133a0721a8257dc0bf017a2bea825c6f9209544c61c3838509291f3e0b0819a8eb71d6c3e75091a1220372847c0dd211e060285dc1570cfe42ec0c150a58b124292897c7590d4144b60ac847c89fb1c8c27e512b813244a639f87aca24f154c892c7230f4d43be1b190eea2474044037512182c613240ce511f8a021434318510b8436442a88ec6850455446e2958630a23304540bf5117a13e422a88acb450306444e3ab879ea22302fc06d510f8b6602fc7ca510d8b0e4372885c289004144260ae815f0041441e0b1819ca20b180c71a47c98fc21f22881c7e722031de482750ff8dae1b7c35e50fd8d0a08b287dc70d21f31a2435e50f78206049a87ac6470de543ce1d890f18b6e0f8a877c68d0652182630486f2a1db16dc12350eb83c62c6a874c55321cf1c8c3b350e580620272871c57b0459438634384c70d79437e1a88e1ea1bb02f42da8f94a1670d2485950db817a036a86cc4bd0df20e3286bc573044d435637d8b450d46434e3fd8798a047077c81150d1835242fa867c76f0f59433682790cb8ef21d02340c681076211fa864c13305e1431e06083e4a18b1a4c24d502f83a6023c846902f0fda06a43a280daa187135c24c509d8b664272860c03d015942fe5a2909f01b542f684b85d6a1771a8c3acc759105942e60ad8681064142de026820ea097412c1c650b58a7e083a859c6fb168942c60b18498a15f16cc1f150ad8cfa11fa855c521215308d480390090b2940be0e9902ea14b1bdc852908ca14f1de412346c582da1a4c24c45db822a06022eac5db0d8a1752852c7e90fda1fec40590a0a1471c145a250a18d461b2c2eb509f8e8e1e7a817d08d205e060a811c7072045427605f83e2a137202c2ec50998d0e126284bc7a110311d3e3a9874ea12b0e34849c7ef102d42463e38740a0b714fc82d474981ba1d242ec508f8e8a1d52834d04d0d45412e35190398ff61fa2813c3b108f5408e5a2901b8f3e40563f7838c9fab07740498fd507194046024804b039540363928760a00314a42b24ffda04e060a7dacfd521193e5606d85d70e931d2440c4a57807202ac41ac01500dd20ce1cb845c906302fc06e482f821a183c14a4129801a005c09446c1807a1b02414c03d2001209e1bd8ffc904700a4808481fa0fa41a240dc359203520561e98f9484930d7c1244813a0e2295a3f8c35920951f961bd90388fc7136c81144eb83d640520f8c1eb03e10dce1ac8372848f0d7c12343bb86fe0eea1c6c4d909d50df61be838c87270df41c942dd86ba0b72102c1ed0409080e0f68202840307b410043b786fe0eda0fbc1eb03ed07ce0f581f283f307ac0fc427f83de09fa13dc1ef04f51e8e1ac8fb486df0d641b7436d86b20db21b5c35906d50e261bd8388871f0df41c7439186fa0e421cac37d072910461c0841088ff136c23f43e389be0f8a23dc4db08f51d6e3d1875a8f431e8c3d047898f461e223a4c7a30e9106c63f881b08eaf1fc43ab47cd8fe21f323cac7f10fc51d1e3f8874680171e54005476f8f2a1dba39fc7950e7d1cde3ca87368f0b1e543c247258fca1c9239ec7e50e79202e40a88128f9720543e5477f902a1dfa3c3c81f0f0d1f5e40f87d68ff720a441347e190521f823e2c8290f891e3e414878e8eef20a43bb47f790621fda394c8310e511f7e41887de8fab20c43ea47c790621f1a3c6c8310f191f6e40587da8f27202c3c947bd9036) (ReplayFast.packedGroup 6 0x41646a98d57085a3492918c51b245f00bc0fc4d6f8c0a0404164829499bb3f3466e4c278a4e309a69bc4e309ce40d2637cd3718de41642138d6e9b0f011c29b839098df361c917844118dd48be6c39219085235ba8e3c4ff238d48b635a9224a457138c2738087078548a63028294a44b138427184cea1db0304876503183a64066912838c8e771c1c80c80c10b6e40c2398c73b0e61489e38285b303b6426e84d8372a44b424c2ec509ba1361e7290fd21f2447109c90c8c2aa443013401d9004a43f10fc5fe521d88d62cca90dc6b5099d486627284e3242d41663019058a42f040c20e503d870e40f260fcc1f019e301a90ac4e309ce44562b883c0899b1c342669156a1a3131404881cf0dee0d248689114a4270d2419e895aa4231c4433a46778e1619da892d1250aa1483e28c920d8cb6154a905c0470405482615e823103f1124e3438492a40f15cc2d252058a3607d2901c5f10b4948062b883c4a3ff08a4283820ea3fb15f41e351fba1ce07d28fcc24b041d47de267816309ad47d626784d723e7058c24d43b780ea15ac1db51f18d121ae28f7c535227947b62998552876f0f4c1db51eb85be0a4a8c8c3d90711453e36f86d7228b18a435c4c2d8c9e453a613c03703f113ee01780291b2513de16491448167006c0594009981200241518c10801330442938037232207e43b687ab23ae00241658437084e30b461386030ec630d41e583888013464401b852703f21d943c191af23ae1ebc7ec8c450dca1b740e086eb181a0b6c004827d09f613e42fc85fd040a309c002838720c211dc24c83b9079630d429685730d6a45e428985a10ab219d2004cc450012001c07d8205184e13dc2988535070e180c8308c3108ee14ac1dc8513079615cc61a51e98c06479e2409060a3cb006c05751e3879630d28cdc1d122292fe607780b08ec71ad4296863283ff41c460b843f17f101c662281ed06c60d9c0ff81fd0ec61c7c2b38071045946461178233231630d27fbc14900cd35f61988ab690431e844104d7384fe1e143b14c618e020dca59fc3e700fa2cf624083c293af41c45ff44438a021434315442f86c60d941b08b3d167e0d244eb41f3a33607cc6458c950886318465182c9085d35ae12180ae98c307cc8cd8c8b08623252221d19b06c60d9489c8c95085e322a21acfd9040510be2198c3e83e7466c13981f30a4e149469391891a7e0b242158c5283e7110c21781f3086a31848c8919b086635aa6b2c015015d34b6008801b015931868c88c6a886b10bc21a80ef17f110d6622843501ae110c01b919b056a07dc3b6873518c234b421980e717c534b68cd91e2886b10bc8cd80ef184e2fe4606843518760d8c1b28605058e0a42221c42f0886314a630c043028e018a221d19b0856349a217d19b06ca3f340808443182e349c01e8d3f085e3fdc696444386ca3f348cd91e506ca04047e6919b007a318401e843108863fdc6b24c619ae610b47fb8d7c8b07161c7ca41f3a33631140f6836306ca14d40f9837b006e31847e691c1020244e42fc850d0a060a6427587650eda1d9c3fa87ab0e46160c8f24d798dfa43722c1c03d188a14d437286dd071215442c185cb0246065435d85a11af147966138431187531860f9919b23ca109c63051e5887e07ca8f1c433184d41c611e918e8caf004400d854f81de02b20f9c27306c60d940f98299227246241608c5283e7466c693827306c60d940f9913923c246220f9cc170a9e07cc117918e8a9f311429a87670e46305c32b854f0b9603bc8ef465786ca0d8432b8d3f058e41c46734657a336349c32b8ce7058a478621a8c52a3bf0d9c1b0826ea3bb08d40fa5009a01216428edc065100215428ecc56b235e35628ebd1af184147562998550a3670d941b08318999b180c7134ccba36607da622cc45199633328e9c03700562f228e8c6030a25473e286822ca39b01d48d78d20a39700ac3d687a70e6e1c8c033830115f947261808309158535e66c484431af1471e28385a89a6734cc28d8519191534ce6998527193547162358392a38714b4315850d0b4133366668c44a3830d8c1b28101052d45e629686b50c5545be240841a999b33348b783ac946b45e451a51bf808a019a8dec033028e45928ddc50d0c5946e60068017024d46de1b1836506ce082c00b82970a1208328c4c36306ca34fc8c48cd6a36b1dbc0fa51b38eda1eac1c451b18546340a8d7c36306ce46b62be8087045913f627e8552a29b439c2a84fc59f8a2e1c8a68976a35746ac5a44fc588923f14233846b12f146ae17e830116c946a628d90e909d546964128066a34320940fa47258e4a1db2666c36506ce152402c821299970d941b38e229987158c3364cb18ae24082622cc45196132f600a80ac988b311421b8cc298f3444c0c04c45996231e48d08c45038e1bac22e8427087a32f48828ccc9993053c0334c7998f20e946644cb980ea1db4656c73d013932a61f3859698f331e465e8427196131e663c851b0a9a32b48d08c4519520a6436e86eb234a32c401b81f90eda1eac1c4843d199a0b2c301867520c218ac24086b519720f2c66551a78a660df28d2d1a1188a31e428d8cad19520a642819061090232e4658803703f21db43d58c79006e146c1c4843d079633342968ccaa347120481051a1887e32c28cfc0750139))) (q (q (ReplayFast.packedGroup 6 0xa40178d98a2d300dc8b4520b8a6e482a94fd29f15d14b067d48e41079a3e6295fc107084145a68b49276830f00bc04d918503e906160c281a3030d451637086d922894af60008388a577248c53a82fd14a94ae641782f29db73b546fd83cd1db54ade025845ea56b248c959c46f15414ac62c48b66a54f4a9c4ce846f17714abe4b8846f16ed027e04f8edb1daa0f2477052ad80b2083a955c5890b162a12954c04320751dc629a92330ee21542953c47108da265a952c04d00960bca951c9392543119c49a529f88e611ac5734ae992762bb42348ae8a53b0f2c3f2529b87a60f8a496c2ff12594a660138daa9db32b042c38ab89da30e2c1d64ecd943a24342348a1a813f027c76883cf1d99027e1e583d51db1026e04f800301354a5e1628196a07700ac032903b0fc920760b083289023207440852958f5649d2565d29506860cac5655295958e0cdc56b5293942e288c1988a149c37386c1e58e189bef37dc76683d31be937de1ec83cb1bed4a461e68e1e9f573e747d583cd1c854a3e0828292a51b00ac02192330e5a0192945c039015d4a260f08196a50f287c540858d15514a161f4902ca50729e419d8a5aa5030b2c0925125a24a0e2293fca7906a226a293eca2313420d2450b527b802a08a2657c381195d449e28c9126904f147c41352718c8e49c2004c1f3001148fe018923ea4a700c48c851bd856a46f24c6c989131947760ee9252a1e700bc8ee4cc78066331a33bc3630ced1a06165917681830304879415b82b61a0293bc52724ed49e6014920489f700dc27d51338c8e44ca859c1d1216544860f291208f471c1c3d15277806e0e2293ac5190fc949ce24083c6a4e314442d58021073e1172937c03b024d49b628c926b806e07da89bc64f226d49a629c853b0de5499e30282c70c6147e629f91f8a4cb006c00880ed032602b2931c163092d498602981ca840714d410140098012305a92fc6090529032627380c903953d9e1c185490169212642485129ebb07440ed81d7111d3d667ac83d507963d9a7accf5d079e3d6292ec1171211496e92d8119022a251292dc8fd022e27225d7c32b065e27424e7c32b065e273a4c6c98d133226342328baea4b309d416152578afa021c26583c6a4ab16fc2895253817a3f4c846481b8e0e206a928c5890dee175a927c0bf0b660f92926c1e90e3613c2925c6050c5549260428489078d491e03d822aa4471c24336514d894242326a6c1e32055335616082ad18fd301e2a68c5f17fa2f3423c8cd5180e0e2c1d692392445335662f854d08f2306c5e68c070716153491c83ac8c5b18143164cc7856a07da65accb518fe0aec66a4cb585520a946444c9185760ad46724c07996a32446038d4d086e331a6a6c54d1a93138427184d1032a317c5fe4c918a9a11e462fcc5f087e11046a14c5f8856416421f8d2a983f10ac64b47b58f6a1db25edc4e509ce32425e6cbcd0a9a11e460f8bfd09c2139427184e724322f6c62f80cf1a3e10b46a48d4c98bf15345fe921917b611e460f84e109c632d42168d49198d2f3662f8bcd029213842728cb79242118448e4c5f874e317c65b8c1e999f45340fb4c5f98be1534667524580660aec0fc4ccf88f241649224c5f874e333c2208c5ea48b10ac5ed4cb7996e48e602680392005317e65b854d08f22ff462f8c1ea4570b2c912c1950249330629985351982333c82c8bdb084e48e2660c5330a6a1534214844119822f6a6a4c19509a1330690c8bfc97b713942738cc1019e35225e6c4e509ce2f6c0678bcc983f13942738c1ea43f0b147f3472d9fb21cb290ec101243700f4093516580f608a2847d08f053a0abc66a508f99ca0a8c6694d7388f235cc7dacd53183535ce23c8d53243d358e02191649aaf13842728c7398e648744a74c7388ce11cc4a54c5f81ce41aa5fec47917fa317c6398d5389c2139c2f88d5298bf310c23c8bfd18de315c6ab8d3718bd355e01b851b07960e243d6876f240a08cc6284d5381de101268bc1dd1f6932be07d85fd1ae52026021882288f348ac23c4595839e423a23cc47909c6355c2708caf1a2e486c6a983d31ac601d42b58c6f0a2a489434b859510121cf404e817109a148969128478a48700ec82e81269aa748646a984271a4948ce29a80430405486e90d802f1941486e637921b0f5a1dbc9028ca0a437357c6378ca10a3648fc69e4d17995e486c68b82311941486e11b8235191132be6ab8479243632bc6b1c02f248532be9198caf2432325c9168431194d32be9168231246631bc92292191ac6346c63787a70e4613942738655195634240678caf0a6a2bf2922c51b0a32323a921c031191d486e90d8478a47b15cc115521b89c2138c90d923ca46b0af491a523d8db61ba411f923c9ac748fc6a984311ac5324663d80cf1921490630282c90ec548fe1e68388a47b19b42728a1b09c228742338a20a47744a41c44d5788f206ec0e18089032e138427184d088f311e46ab8c69087231da6abc4791aae486421284391ae91d6e3ad83e2a473139427385350a6632d40678d1e9a9f48646954ccf89ca139c66780cf1a9d48de0808294a46b0aac66a4d5788f248646b484291b0111e623c8d3113e741642138d6888f3355c21b83d120b2022427081bb0386138c6958479171a12dc0ce89f2a467323c1188d069aaf) (ReplayFast.packedGroup 6 0x16cc1b6539b89fe141c2d14d7d837e066a55acab51afa2b0295cc57907811e3e09d91371fea152495c477b8aba156405a41a38ef61de43c787970642068c85150d9a1da436485ec7cd0f01301e6038c6e86db1c1485e836ca73314a4283856f20861592392c72503e14e5e11f9206a0631c0c818539583520f8a4d3c331134d4e068fb928909ad4dd61f48596a6e30e0c9ca4b4d93ce2d3419e8b6ca6c726a453c833d14b512c654c8aa5096226ca9a8c4b7270148fe28c923ea4a7147c929533f8a4e4dd2998c19526e14b162bf9362a52f1bfc94b52b783aa4cfa956c6fd2661431e2db90c689d700a427550f38a4243ca143c68d050d1d3e343874ea547193c96245498a924ab2942c575250944ce09a91328eb7137c3ad4953a6a2254a94fc04f256d2ba6574929f25454e562a08512a72726ac52e832f14d54e4643e840911054e3e2ba83c0a68f14e42e4507d872e44da40fc81f20fa10fc2138e9e8b3f03cc2cf4ccb8a4e00dc6654ec39d8637ca2cfc5e70802167a84bd09726bd4ce64b2846916bd425638190950bad167e99c859f0dc21b6435c8577228a096c31292fd268d4d6e5518471124132be9ad935e8b3f15b499c8caf26ce167c97e825b268d32be99c86e10db232bc29c90290d7215b412d83f90b914c8e2328a90995f4ce437086d9271e451435c86210aee096c65793230a254e3e373936b2672096c2b6826326b24e3618c9385a26e26329b6d36d14e9403e28d8045201d293e48c8a6b05fa293a17fca8314d60bfc5275339a6724dfc1278268a6734e1412786e10db215dc988933902d14e2e535881b14fd4d662a083ed0b91425e84b9358a7134d6c8515387954e29d41848922a70b0fe497d824f26414e0e22d898ca6b7425c9ad4ec39d820f34761412b825648029c0c49f13614dfe0f38378a6fb20940f8537b884e3b72772c5231dc94de62308a7ca6ef2464541830914d5433e61390cf24ed4d1e1d683f9268d4dd628f85191dc53e6628d85210a4e3e629b9c53523514dc601e8fe481670044059536f82da38c29b6ca65065e26d29aec32f26b940663819018a6d7189491153698086403a9b3c6d90dce4d52807c029201e07da7d7cfaf1f3a10a47c74faf884e10f47d74f05808a010c7825339858e1ae2307c60f267136860198da0a6cb14840fb53638a3e40fa764cdcf1eee3b247b0802b24ea433c275534f8aee1722992d34f26492b16562892ea6c31b8436c86bc995f0fe4657535d82ae466a496cac5125a24ea997c1d706124d7a957d2af08e24d72992d32f26494afe70e82351d8d1bbe083841c8ddb1bbc37692bea6bf1c141b951698a4e45a29aec46d12d94d6e38285d6a127424c2ea5119839a44629acc7050ba54d5e312866ea6ab189433853538e0a174c84b90a282d305a4718535187060eb29a7d32f03ae0744483534d852e0b52968c54125a14cd625c838c9f0715d41f483c092831bbc3768577045a4cd403f81ca902b25047c1881507b60f5c7c34b4b866e2d2a9a5c0470409176e26185da8d47161c3515349836a13c29a3c5410b914d161cb845ea6870cd419b89ee9e5f3cb479b83cb1e5d4a5e3809296a68300e4056533f83ae0734452533d8ada168299dc7fb0d394ce6086842091b74ce499d88db060e225a99dc303060a227a99cca47119a0c2444a531385024c4c19452cb808e4b2a1d0c3a100b546868d08066997b003465e5337823a065a972c6e10dce4b9294bc6f516f13d560b09297065138567aa8e1507b23d0a99ac08326594cce1e68e8ca6631bfc3808b74a4bb046492e40c5818a016a411c04510454cbe0ef81d303b223f2996c57704594cae00d8294a653031409b805aa64313fc9905327854a3c32784cf391cce0ab478452f1a3924bc24f1c32b06820d0c4f1532592da07344f5495392a64c8e2a083aca64314042e44b5b82b2055c5ad4caf8a1632ba98fc575078901e603c807703954c76006800f01a94c6e2bb8228a633020c0e55317920e04644a75315850238c4989c1bd05dd4c462bb8226a61f16242c58b26850f0a1c40e530d8202460a308c4130c214c2e284850d0b914c261818a46937b26f44dd832f156926f61a0832b13794c1e17782ed026e083a0b4c16904511d662618758a5df4bbc49d846f15d932be28785c883df07bc65753058ada168a981c28106514c062bb9164a5ff1b8436c86b8a5fb14e42b252fb8ada169292ac5c324a94a467b592911ec13a7674e84271d194be61a789bea5ef00f409151c9870e0e0c22b4ac5a3922b1297ac3870c1e144a979c3a300ae0bca96bd2d71256046447952f18b561172977c47108da24e2976c16308414bae198867f0c2e1a82974c0d50395406e22e901b08ad4b9e0ad87c901814b9624d81bd08bd1d66350875903014b8e1a489c08e9f132c85841518e9e0542970c01b002e035296fc2811ff14b7609d82f2a07312f489d834f20714b6e08a811713a54b6636c86e70cd94b5e08a8117137541d683a838ca2c707640ea88b681930784064501b826a10823d1c2811c611e2e383901b0f450b763c582dc80c7458c03152d59fd604f2969c6ef0dda1b9c179832303954b461cb85c8a59f0c0c17e8ab2a59b3f0c70b8e0f07963842965c53707294b260b6816508414b1e0149279008a403a962c13b05e110d621a8764a587)) (q (ReplayFast.packedGroup 6 0xfdc2fb85070a86121c1e045478a8e082a8c2c3d907a63c6407a83db1e3a13bc8c2840507ce3c5c02283e1004a46246c387b70e561cdc8ca80f519923c2c1ba826ea32b0914905518987b23ba48c4824b041546261ec80f5230a3ba41258547836a083c137854706ea0bba8c2c3d907a63c648c0c3f70b2d3b462fa805d1da120064008552a27315e424383c687d71804210408181020fac1e1512da1e63aba87ac487257142fe3018481084142a62958f22a13f0aac15e82c11cc1424e84982a905763c52849ce830546399230cc2990c31424620486cb2259405625b881a9fa3427c06c45e38e12178c9f34ee58a0214343194e9da302278c9a189da9c77139487a4d3f8c120a5a2c1c6f70b0534e622a83a2834b149490440df80764ef206cc0d9034a037a698c1bd0651349e05f90be9a4302fc848924e9a071a2482846a38dee1a8a673c71503ce40aa66bc71527fd32b627f85090c65322e106820b0a0e49ea629c7151a99305e849908c97ff1c549fc4bbd8be2169a5c5c70320290ed60b1874f099640940cd83b503392bce112807f26312bc61878ac58c8a19d2559c61714912abe51d830715052ab6162831a908b2114010497d955a4c244be4aad860a0c244a34a158ae20f1a004c00917fd284e96a81ca941f08dc6f849778c1e45ec167492d925a2b12432c5270a363d0a392c62b0a121592340c5191dc91646213843d1c75025e01781f9230a025a1c0caf315e216345de427984f22e2c232897c84f3118c238897684ef141c280856484eb143c28285a083fb3fd47e841f1a26e152495141a38c8a0bba07cd109032d01c668180f9053201c41178c8b188a0d8c1b391ad047e08f46908d39182e15ac1e98521200e473401790a90eda1a5c34c873d1a7e501c04e8c5302e20cf416582c9085e34c467340f999160d8c07c81a31a060a8c51b41a381f2322c0f88c17005e46c40d141f1847a01c20d1c071045e322c1b183671a0646b411f823d1a4234e460b856b07a6148480391cd21521db419e8cac81f30d8c1b28cd72312466489c91e11a4d01c66458365142a502403881a3239a00bc13a8c5303e2335c8c482c101f22aca0f8cc4506ca0aa40f881fd156509d664581a3005e4734a048071142a31141b183652272335c0f881fd15660aac14e8d3f0d02339a0fec1ed04ee09d40fe88650e4907c61b28367155a09d4557407180e2068e8c78c1680e30a64645836706c200bc038900703f234e48ca8d3280e347341b0836500e22b0c1b38aaf0532285464583630eca1da43d788071602462c1138d211a72159c74e8521076e42a41dc859121da0cc433e81a280e307c466b82991a06285413c827719160d8c1b383611602462c8c782271a4234e460b856706fe3a742909007005e42a43b2876f066201c455841f186c60d9c0f88c532382143411341f186ca0a6450980f986ca0d8c8cc8d270702322c62281f3005e473407c81ed06ce07c43b2871f03fa283a50ac363142a50266818c8b0466462c69c5407805a05dc04e50098a4240248794e9d86c62c048c78d2107a6305a6c0c5350aa135a61b18365058a0a3a698c2db19ad24b61b4892c98d33a7421f842b1f1d22760eb81db113927ce03e8ffe888f34c422389f31b01111e22384311ad231a2895d12b0fc94ec6079826a9ad348646b4436d8df616249d8836ca1cf146c93c90e723d910d621a81f4a80b4b6c491540382c60794264819aa43b451c0b08b1b243a066a896c4ab225950063218456a7ff0c4481553eb83c2029c0ce416b82d64faa627cd0f1a0a111462753fd9ff2183c7fa53fb8a5a16829fcc30f1a994fde1859052a7e705b4862841f27e54fd60b693f38d260ca29f8cd71086634ea897c349225d4fbe3218832a25f130c89785daa7db14ac31553d3870a14b49e953eb82ce00829f4c43d087210a469784811a514f9e3bd86f2a7cb00ec7f253e3838a117a862c16d21894f86345868f0a254f7e3b790f29fc7003c7f153dd8b0e34ea9edc53b0c8e144a9ecc24b0a914f5e12d85488007137c26d8002a7ab06f422d47dd8ede1f729e9c5710a254f4601893bf0f720e222f0c5e10de54f3e26f84db09ba13645d5839717454f3628385a4a7971c449e4c6430cd94f1e00b8122a08f4cc46384d6b8466411a1dac07d007a35aa001c7b30e421ef43d283b500060e229e2c481003610829dfc4df09b64efa9e1c721071d4f0626f84db0ad60eca8d3c4df09ba469a9dfc07507694ef60818020a7771c848b851cb808a0e3a1dcc56b077101960128064a27b14d402187a523963f6489e5031896e40c23c5c1df0f1547f630e862324a947961b286450de5157604391fc8ab315742ac85129f7700448f242139f76084a9dcc64b08b9180630586070de517fe30085ff0de512a633e84a90d394ede1a38b44a76b047408f80ca86d71d4c3cc836aa767190431f8512a7631b2c34f53af8e2a0c446a6507f8e2241fc31f861d0cdd456e0ed915a8e93076c05f87050b661d229d6c5632421456e8ad80dca753156c9d453ab8d0e1a0c36f92230c46406c1ce80b4877f0efc1f953a98ac202d29d3c7090d6d106630e922280d7190c22e40698832126a000c06b000201a29d2c5450de5186630c8a470c362aaa9d1c1db16891d2e01981f70e96046a9d0c60308354e7e2d99388a73b) (ReplayFast.packedGroup 6 0x1b9c0de81c506ba213c200849b07e61bf441b884b108e505442283b1017e16cc85787cb0da619f43ad885291033dec43d884da8122224238884c90ef1bec8ad487390ee161c439487d87060e141c38884907f0ffc232840107ea007c00c801d00260e141c38837108a211c43e84cd213e20fc425809108120ec4717487d8032004c00f801d108a213c224838710a609d47cf8587024631a243cc463285d21c6438847108da2132438c88908de2142436c2750a2214141c384710c562234a18888a907311b442844a9a86621ec23dc83910aa0ffc2668881278a21e433e886d093a1444282850f0a160e141c3887d04ea161c37b8faf0c2612a441588490f2a4e4423d84271f0d20e6a19887b07fe21f4200883910da50d41fa8870a86b073c04885b3017e160c06d88810e82427c3e38879076242baa19c5110a0a143c2858c789edb0f347b654318b0e3eba7b8cf71084e3d8a9c8c46f10f64f141fa887910da0ec44384f9fa78a0ffc1fa82751f3e212c1c383b110e610242c38e39079a3e3a7cfc385070e3e7c2c393911c5e0f647c04f9f87060e141c38fa108963e7aa17c46510a13dee2308465109931e62378848910b3e042258f7a90eb31e49d1486b8122477242bc01f00320074009884490870e0c1c39409185a210c238886a8eb70e0c1c38459038a0e148e486e707e606f436f849b025a5024616801f00320074009883b1096210c428884706ba11b442683ff099a1004427883f108a20dc2d981590762073c05f875a90770e0c1c38459038a0e148e486e707e606f436f849b2812007c009847108de221443a8889099a1004091885710de20ec08a809107623792a16c6450ce106060e88159030150ae33e86fb0d4150a6322915ea84f070c379412185960482a12c2cb024d508e2f88270a4d7149c93554218c8a0bb2613c2af184d104626e84db0821507e00587c3077545560f585210ad645540fc4e9d8be216824f1ce9d13c534c614082ed05d61b7c698529d8a3e4a72a0ec52703e94d5636f86d50ce14d2e38493548a6f14dc9a5541b8dbe1ae2a0cc4a125cd502e0ee8fd39fa60e3284fc4c72815424e84f9092a82350440cb541783ba4252a0ac4df108d504e0d9902aa823058414b540f83c60de2a06c31120a5502e1c2838709251f2685787c90fc5502632191c8a7ff185c25453c589924f129fcc8170e8e03629f3c1bd036a066a9e2c16322611c5e38b91569f73034c7dc53bd82ba04740cd460b8c16106a8c3c56327953b6e2c390949bef37dc76d4e9d86923a724f1ce9d13c6461a96fc30d25bd4d4629685a49c8b391415e90929c8b4d4472b82a71c894d4615282bf1d6512c69a884b0a6871acc35686f2a67f0f9c900507587de4c72252c1d3094a41d26adc3d9079a356a825c4bd03a6412a8e8ca27218e29b2526c30305f22932780c383073a4744780456f8ada15bc3795319896a2a12974c07925d14b761838a38a5ab29dc533833115554ae62368a42a4f70b2c18d524b8c8a48363848674a413189c29751bb8a0246ea086c10d1fe9478609a8f00a39b180c2104f998dce1b6433a4ed59f324cfc76a85151da5470630e86230a252bc638a8af0a36325cc19b895aa32b465473a843d1d05465621f84411ec5462653f891908e62a0a8c2c6430c9e0c5a896c70f23e1449674784391d1142a621f843d1d4d41361148225202315ec1944f1d8a8a190c1d14f1b820649ba780c64308b53ac632a8f00813301d404c4e539ca60a947584f1988da2d8278bd24b0599105e1c1839d026a116c20b85129dd3146429a91249da304ec1d14eaf8c064f4a6d8c6b5232d361e35a93fa905f20bc7fc4cdb8e121ae436f92229993162c25d9094967b15cc12092468ba71a7482685d28a8f193c96e4423829e46fa1c8c043199106960d28eaf07b2151c6d883a71e2e2cf478d844b08463c7c29983d31e320f141f0839106f9069600783d900e206942a38db119b6361c80890049d5f0f641e9857d1e31361e1ec83db1e3a0f4c78c84890ab92cf61ec83d31e320f6c78e872b890215722a3c42300ba0eb41ec83d319523c620fec1fd019d108e1ec83ab1b620e9478b83d31e320f6c78e857d010e49cc78d859707c20114225838f07231edc3b7912c80cb011403241a587b20e442a38ee900b201341d681a507220f642a38ee9009a01641d680f507b63c742778f171b623b4420283e1002e01040da83d31e321c84125838f04de388c224844b06ea0bbc78d86070902108a0d2c3d907a63c641ed8f1d0722005489c85471dd2016478b804d1b623b4407a84ef080a0fa439580250eca3c3c0d28eae8e5701c466d8f2321523fc4836454787b20f4c78c854719523c5a2a3c1fb072200541ec80f507b63c7427781b7036a0f4c78c838b0a6e016c1d58f1f0a2a151c3db87210e561ff49068f0b06ea2cf41fb9194967b10141e185cb0902462478d4547a026361c22583e1167a3c6a1c8c3d9230a36c41d38f170a8e3ba402383ab1e3e14cc28a80f523620f841fb83910f6e1c8439587fd241a3c2c1ba9195a32a09ba8d8c3d90a8e3ba48c28db107563c7c1d38f1701ea0f6c78e84ef00e2336c1e98f19080a172c2f385f723123c6c2408601278a0f0a8c4c5150896404c39087fd23a9151e1ec80f500e2336c1ed8f1d07a63c641258547041e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c27281bb20563424686844b238229bc25289ae97a34854603905909ca139c8478c47019e416c5e88c6518b62f1c225814f12392f4690a8c07211e311c82d82f520b2139415a8c9717b62f44225891c988f311c15a8c7aa42b0bd490a8c90a46b1b6c374862f24aa19d290ac2f50dd207240fd82f1211e346e68d8ca70566322268dc2b7055e346a847c2f51f9a423c63f829b1911324690a8c91189a0abc62852159906310c1588c8899c348d468d82a319c144f62f5900099ab112c8094c4989c61394624903d19aa31927dac0ef04d5357e00693c697a305240a58bd09aa744f493a4c2b88f230aa69ec0bf0b6616247ca4d258ce22632612c97d16ca25941838b10971f30945c784e526f12e3e270897909ca11945c3449f896a127c5c74cd59aea0b0464b4c4999aa31dc62182ab1891335666a8ce10552329a61cc50d0a061692612cd2518723092692c3c9079e0f447da8d3c9873485461c4c25a76634946af83d71aa630925e6c043008a2f326b2c00d1ac94ece1ea83cf1a49484e11e87749873138c2739035187234f41ed8c1a98730f541eb8c38906f108430186830d75170e25c881a8b7f1b9c36c85c30b7e4e9433845efa42623ec19888fc84f70c2c13d931305de1b5441b45e18bde17829d5c31126fd20d60078834a75300e489153a58c4e187c289535ba6b611b6236846f12494e7e2a49136a72b04041648126a213442409a8458a723068486253578b6a155299dc4b920454cde37b858722d54c0e32186709d133a6c74452eb878e0fca964c587195d4986334911a90d712ec43552558a5618ca8fec05724c147262b0855b0a253ff60488ffc951f05b434993028e0f12e482444a589c613845478a9102b21c1c2524f31810e15f41144ead99620f1c2bc86bc8d4f158c353442d9e663cc42168f2c8a8707ec2a1853f180d0ab676582ad1d5947068e084cd15214706237891ca34b03440105151868a408a898c0a9014616aa886c603259238c2885c52b0c0619a41658630a213115c89b86470525441e01b91a524d5438629f853d00b6008276dc6870d710e1e25685b3070d33260e98cc88e631b9c36c866e8aaf494406e80db008a009403a80670e6202722aac4b91db513ce2ab84f30aa93fde0138ff68a8315049d240138026470206fc01301bd437600993e0a193004c9ed416b802605aa07cc01301f142b60099108a13f004c9d4509b80264eaa3bdc0130ef541fe009907ea0ef004c9d9507380264ed2822c013219140e600991fca067004c8854fab80264952061c01301853e7e00991508b8b004c2e24f91802641ca360c0130d813e2e00990449f13004c81940b5802602d2099c013026516ae00985aa8043004c01045138026144a352d0d30d491a7625685b30b0e1bdc33e838710561a727c3c4c9249931ce6398a469ef7158c32192109ed70704a134f598dee4432424c43910913c8601d942493c70da44f14e87879a4f4269cc0372839331e2a28d388d03149c340489d8a36331a0b3c1df113901a60b38068883318fc20c4d69820235a2065c0130195176e0e685da9cdb1be481c4e378df64baa704c15d266d35f679081a51c11330e26593ea90871c0c4214c7982ae060a5c5c70d21c122360da82f29117074c824488983c6441a443c0bf22b522162d98cae9107076c9af488183b64e7a3e4c3b10f9121fe2d981df271121f634386ba90f712ec81148798dee162434f48738bea15920a8c1cd02a20e0a438c871084e10ac73448719cda10fc79f46a7907619cc32283128d4b1a9c36186a48bc70c2c6a644f98026178a13dc6df0dae504c1944205840a13e413d486f865215ec8b2486d83be16cc4224857849609a242ac19500fa43022efc5df0bda17fa429c5350a36154a428c6410a95213e0db8d7c909b0d0c4fb455980261a343488558909700ac4134849887a10a47c54847887210dc2128f90908b1c1484d484383ba437241fc4b3103520ee3888cc28b531ad42d448398e124d5a41bc1b520551f2e37086ba8eb7191417847199f8e384a31bc6df0d7514467d58e371f120f4c716450f9eb23dac7b083c91ee9142e0eb935e8a0b0f8420244a9838a0fca23dc7191a990e1e3e6879507624e548564383867a41da13ad33b0fd1004e13a801328121d6a13ac383070e004c22c81b504ea472436b84f110990e1638984f0803f1a2435d401988563e2a009c2750a221414287850b0c6e0064424887b0026457441b401380322154287850b0a0a14444248275003e004c1c38123022a3a6c744801d884a3a1a00cc275003e004c23d88791ef6048c38983f509e206cc8988465003e006400e80131096211c1c2884488f721e413a915d1ef510265c5881684eb1f2c2548f7b07fe20e43e584a908f600740098401015a06549e284cd07ea09d41c38c6910e60e14443858711050e161c2838708120ec443e843f1d2520e63e584a908ca215a3e5c47b0a2214141c394090f96065441c84cd0c56207a41cd40910e11f2e3e5847a906f11c443f47cb803a004c2a746d38692408a23dc47b0da61d6e23788388da711eca04863789d21444282850f0a163dec63c447b910220fc31b940908f518de31b887f10a220ec1ff886d10dd18de288801f0032141400e850f0a16004c1c18385070e11c442491c908b2210c1ff86370dbe) (ReplayFast.packedGroup 6 0x1804713482f905e3fd2790cc1b04153b2e0f081989d2f2fdc40a4e3b8c921b6a6f2c709178d368e0598fb69aeb0bf452c4d7383424422087c10f0041358e71d864b0a25355e286822a96df0e742a544e589ca11bc2328b6e9a9f1cb40334d4988a2072a6a1c1d9112d34fe9198e289a6f053c0a58da28c2343743084d2b8b562632692c6011693041c713430196920c0268fd3331d2d2d066f18deb07963792180c3011681346e21f844108763e5a324c64d0c92144a686c5790db5342633086670db5341e2b985129a03006c09e4cfd8c12255a679c35112e51966679865b0cb23de2679cf390caa3cd2675c65117a9339667086df107121be03d886f044933863128cdd8e121ae2669c193031a072a660c677202e133a65bd27f068a0d1c4dc4cb58b9647522d4c52d0b51329e79c82c11ccd0a361468512994341dc4394c978d5e17fa648c3f30809323e021853523b5322615c8eca990701e40574c7f80fa02ba63dd2110ce614b483b4c7782020082637c0eb01c2072a447cc6f112a04644474c6f822a045c4514c6598ca37ec28a8df898cb146c2908e4098bf05ac24b4c5ba0ee167c4394aff820a04f24a5cb1512960bf457f4c578b56116204cc02f0131314637586dd0ce131363048292891f123c7b545938d36164a24cd0dd093131261b185590db506ee03a81ba988f05940104b4985fa0c245a442ada1260ab47244c43a1924bc213dc28104f530ae38684c709e1307e1258f309837015402881ca982b098c18c48298a2e3f5a036c04b00da01244144c0fa546107a605c01b024d301e0c481ca9807020c0e54bfd83c642125fbc3c5078615e424b4bf18c8619d25f3c3a708b9033e06791fc97c3033c8914bdb819e4ea22a0c0cf0a81178606785e08bbf033c2ef44f9819e13e25ecc0cf25d115be067856e87d7033c1f54bd5819e4d0a509c0cf14252bce0678af2979f033c69f46ef819e1bba5e6c0cf24bd01e606780788c03033c30045ff819e17fa109c0cf04252f2e0679398978f033c8f24bc1819e49a25c7c0cf20a919de06786768c13033c3044a91819e4522083c0cf020d263e06790ee9053033c41446c1819e1b024c4c0cf208521ce0678f8a8de7033c7f846e9819e3fba371c0cf1fd51b6e06786f28397033c0e544e592da11844b444e3996e13862379322894b1c4c9e44447805e00b472340cf894a0eac0678b8f1a92111a23cc7210f4a494a067c0cf17aa109c62f905918550ea62378b328387464c91840978462025a0ddd007005e464a067cbd5019e2e3c22381bb183648ac62f8c56819f1384272898d019e2e3c22384e109c62622067c4a5019e1b6c3748d57148e0eac33a41bb89c2139462f8c5708f2263482c8d2b094a0ea468f844b1a0e1b6c0dd866920561b8c27281c3152221cc4b482c90c4a0ca44c7833112b92a4627084e508de2a42252c4a5178e2e3c2238bcd17822f641528bca979b129469b8be117b212945e380cf171e111c66583cb17972f549168bf0894b12940a782f5171e111c27084e50dd2138c4c688732696133a5e3cbc717b6109c6474bc7894a0bd45e68c1e94371d9c39191d4894b286c5e78bc717ee12945e580cf0ca619a46378cc1235200dc5ec4bc797ce11045e34be7a43210a45f34bcf94362f3c2524bd18a0615925e7cbd1179e2ff41658bd497fb317c5fe866918ed2f6e64b921918852f3e5e7866917ab317c5e88d4318ee109c90c8d7497a3317c21e84291a9e315a5e7c653019e1b6c3748c6f0cda330482c8bcf192e10ac5e84bcf805246a250dca1b179a10ac6794bcd8db6138427286e920b2349250dca1b189929be0148d6294374864679842719d5262631284ce90e7033c27084e5129e11844a54801a0da0bca203c5090c610a9611a81c987b245a2067c0cf054a0a645c78447080e2004537898903920aec5fe84791e42040409281951815072620381c91a1a10ac4394989853229bc5e881c9183d200620380cf054a0a645c7844710022f545e58bcf057618145e3810123062f049308478900329bc6378407054a0a645c78447131231fc5e8860502221d8c4008515194126265378c6f080e301c66082a50532146c4008111143635cc4c485530ffa200c7ec876f23de49e416c823319b9262627084e5131120066378bcd198213842728bfd1fee26244004a6f880e2f6c0674407880e29bc2138d4294df10a420346f18052010c03346998d32209a203c1c9192e35d415e8d0c8393101c82c92191891033e06781c91a02339415e8c8289ef006c11541c9819e0a9466981c90dd213dc60381fb05e23f3464844f7992214ac06782a519a6181414c8b8f088e1bc437181c90db6138427286e91f9a04046b7924105e2460c67e8c8309ee18cc2a18c0f046a004c10e8ecc854b033c14c8a6f054e0a941518ca719062f445edc66909492f465c7844717fa11e49128c0294df09cc65a827310e633846444873853221cc50dcc51171e111c23c9225182921ce0678ce5053219a429584e7a236142443944a589c213944c640cf9a360bd406781111921033e90a8c0705ea1ba40e48bd105e214fc29582ef0c0a144c5c7844720b20a6427280cf192e310c5ed81011ade49042258c8923063284601821d046e286a067c4e509ce0bd437481c917a20bc406782ef0c0a0a64157923520b2)) (q (ReplayFast.packedGroup 6 0x515443948ff8232045c47f484d909a2c444e58349164d51a634a8d0881c7038c7e34e459c8a3b5aa33c9e51ec551961188e2ca8c710a47124e4588523b3a4f2c43d08523d6a156ce45055921364268b67069e2792426c3411099518621f84271cf5517e1548ec69c771abc3548e3a8477025411d4ed9837a3b62924c571249105ae0b5849aa8bb00e441a80aea6af07649ab4bafa89208b236ec6eb0dba19b2082c105175d516e5b783eb21ba1b6a7e3c6e3024d05464e58947164e05445834eeb8e261c343174ac58e262b12742c6450cd938463448bc0955f2abc48c4d1f92260bdc48b47199f8e1c6477583c91c212d065a08d1f07a60f64742545988de249aa2bca4308de2442a2ac20910a143a628d90e903e9514e28683c0891f123c25b51fd9f961814084c109020a47f4148545197e2138a5c4c575078d25ee4bd8b8908d62e5a971c31306ca0fd434794468cdf1c243374d0d8e1e4b8a2bac5751a194b76240841ca3f70784842485390a6146c8fd5123a2464b74984c30926114b7696e8a76a89f3794189544d8d56509a57bcaf708d22be29e4c4190b8a4f22a25c351068a2c721d4c46507514de69bc8a7ea89315ec2bb8d08a88f4b643898673284e51165e38312a2eb0b048ba505d8b4e1c2482e866c9dd73f1c7074de3806e378a6fecdfd034a3baaa21d2091fd5435636590d4a8831c4c336543f8e121aea648c3a7192138ee1b28e3aa6df0a049b7543da036263298fc7b520251a3e98f83c507861a3c684543b8b3e2f52a1cce27103d50de98f91390db550d6265819ea86715b48214b0d961a29e28e7c323239e0a5a7cfc6451f3d50c652e8a6b06622a120a8c11502a1485601892149bc700bc0198de2a85f05849f054278dbe1b5433654258aba4fd48d6413588ba115c09a90be97a314245e8541f8662298a9e6c9150662249a9e4c70927914c8e0dc81969e9718ac8ce8f4aa0bb14b4357856f0b493a4e27f93cc91bf3fd4307939e91332264471846b11bd398e008905c85530aa415d82a31cc50aa678982a91cfd379e21f84271bce0f34749530f8df6221a82cc2bd219d2ab641a803b00de411455692a49db306d40cb4c498e223122036c01500d9271e9878ed8937b271c4de49c3a0b2270a4e3c33f138d426e84f909a8deb1bf437a401f8e1e007a306c60d2645331e02b8cc680d31a2c034454383f6150a897c37f283d21d60e788749e033c0403545d38dee174a895c6fb225d4026015912a86db0d1c1b64bcb846a40223c7c64f0f1d15b62b68bcaa83b064c0c68bdaa5eb3fe410492f4851b0aec15e8e7282cb05941464ea3886e3a8a892cd1b22493a8e21e8ea2a8332de425f8b60a82b141c00a820ea6c729cc551830912412bd657a8b05162e2c64a0c8b129e97191c22b4d7587963d2a5d7c10903952d466dc83d91b81269e9b189a6961b35d449349e193c22c3458c833516a12c365d78341161927864f58baf13c14d8e9b18349065e29a24d3c9b9134e26a2a09c6bf1db61342a08ca43154a0d3c4d9428d843a0a3419454098b56116a0ddc3d303754fae25a8b669bb307644b2477b8ef6423a6cacdd91b2a0f2c6cc4dd987b20f346ec53e1810608b21c6c4b3071912de08383ea871b12d425b89f684eb1be413a838ca0df4e0483753db8c86483297cc93915da0c2456951c181423f226b1cd630db526ee56089bb156d2ad65658ab495af1c2c344908f0d7a0b1c8e08e309387270c97c8ad6a7a31c2c35e4aef95de2b4a9e4d0771fd61aa436d53c7810a0f0a052c60305a9028605080a5004123ce479892ea78b120c26753b58bfe446a4ddc34913754ece344908ea5c71a1c36d4931927a12e449847318e623392577d2e315dd41fe08e811f004123ce49e834911e5270e1a18341138520e650e846f1219070e01781c28e6341fc32088388b7716e42dd93a50e61150e6228542a2ab0dfc8aa53a98e2217943318c48a73f4e7c2a34adb92622b6c2348adc86df1bec34f90d306dd4e6682c89c9068e27529aed0ad14254d0e19c89c8a43312e490c533985aa4cce20f881ea6470c9c0848296938f0cb41a289c6801300240ff52e986ca04cc01081cb02120bca680cd01039548b6296922ca58b504416a52a9924229cc17e8a52a4ff4ce45b05271952e249c2348aa4a4d31b8c0915261896e12cc4d5525f94e62a8c53189b3246b1c049ae522d8bfe18aa90cc4c51365485601a8ddc96df192c5b751fd86c6072a031c02900c547be28383a29dd300dc77451e582660c628edc4ff0a1218aa8e0c16d09a146ae29392a8a1df16ac09990eea35315ec113473b94d629fc53d873b1451464e2bd86daa30708c470b4fc1846608d47064e1b9f82386a7c5c36306463e2a7e0c3d31f8145262688edb09ad44ce79b8e0d07b23cb2891c911122e0c1449251098276193c14082f2a1df14ec32850c98bde242a849c05b2159423e38586b8a0b717fc30482d4a0b30cfc1a5834d13dd16762cc859d016a38ea82ac64302790c0618091aa8d23020c1154417a4e2105c899468d8d221a348e450438a521692814cbc120511bfe531867f15491bd637f86f51775401e2918527258a3b9a751cd1b1d453fc6321934a9fdf1b9c36c8670821b04347fc4feba0ee19b27ebc56f0b453e2e0e581051899177e29685df0c65340600a8d009e73) (ReplayFast.packedGroup 6 0x4341d2886d01ae10142df80b708de248c48c858b0966305a05bc0d70a9a24845508a7f22c6024c2c585d5102e20643a387a101b6220c05b8a7307e61c546a6901d0162385a436c10d147e22d41fc846f1246246448d85b310da33246f348b591722244459858b03b211a42ea88b5102e190c3f7934b0e0e22f251fc921154222dc53f858b0baa20643d0850b14e61c546a693ab1366169c07780951c2d244ea07827090f30fe41d1479b84ee410a086c10d26b51e1e95c8a46821b515c41c810d1ef6138a1b7c2230259043608686731c76184c1b7879b0f0e24844918917124e0dc43cc879d0ff6202c68d4787860611bc539436f821a19cc309887906de1e1c490436f90f20434339846f0c262a845398aa50b120cfc0eb836f0d9632ba43cc10d0f371c54a2845c1949a347a161c07b04e7093c98d410d907209cc161810d1486244451a84690b8228fa086c79b021a245c17b891306ca21e2086ca4d06060d9408684e48f37158c2a693551fde1e6c48b82f7067e244c6f28c4720fa138a3cdca4d0606170427242c3a8ae1c541b082730ab6158c2b0854d0586503c8a9865f09c64ad40868a510f362482528c2f908de294a204c4090ba90b0e38a836104e620e42b185610a9a0b0c309865f1fae29444908923124e16247368e9a94a3158c0a7887914aa34dc6d68fcd053a36ca43cc10d09c50b0e38a93551fde19c45e3864324e20b0c49089231bd2205c3f7913b1d350b0e17c8a5308d22942139d45704e60b0c2378917107e24623c3c923122e3a2449342c384e621e432f855b0ac615842a683610586248c3c3940f0f3721cc47885ad20611e1e2b182c312460d8413988791072249c1a684e3226a434c12f8890858711bc139c8790cbe184c41c855b0ac615842a6892115423144539833f03ae4d7c3cd87871e6e2a9430e84e3022e0b0c1398ff914a6496453183631eb53cde0eb833f0b120dbc365909698a321e432f855b0ac20d8462880130aee21ca628c3610ac62a8449088790cca197c41c85611fae2a942c48dc1029239c46a6812490f321e438a915290f331447f788390ab6158c2b0854d10f2248449189171e6e249c5f3887290f331447f788390ab6158c2b0854d10f2290c5228a3908d2422c51f879d0c86202c4398de9149121e643c870922a72f9c33848799072158c237854d14e62a84552833f03ae4d7c2c48799212e1fec365861b10f1434e2ad85630ac249547728e270c064b44a004f5b9eb621ca2e0c3a5226d04362b092a303e23fe40868ff525ea48a42e0868d0de53d6e2e2812c9e6f422c3ce880b1bd1389e332865f1c4d3a6e6a688f09d13422c1b6d0d306d938ee5f3920c9c4f21cc2ff92549c4b0d841b3812c9a370d3468d92509bd316242ea4de791e2314c48b4d1b8d9621e2653c1f10416152410681392771295652a82f922a5295652a858914b1311e49389231242246c48b858903be16cc9a94be78c86138a5dccca71d692ebe08282949697339c62980b0955b383475a82351e6d278e95592868d4f10042cdc3ff04e10dce073945c84d30ca41108c4684cf4d7c1b992ad177107fe5a58b6683730cac1a18b56825b099c2018268803b00741b28313063204b416586250c3e03cc1b388351cc609bc0dc83ff038e070437581ff0112065c26b8be707ee17c47138e9726f104b600e8365063203cc3758367107609ba00ec0f3003a09c409683a7063244dc0a8c3ff131904b61d580f3074e007413885e707ee0ffc2f888351ffe04b42fb8151062644dc347866126f251241158cc110290546a398266825b03cc00e82710d4e17c41d585f728864f2c41a8fff07fe099c09682d50446417c5808bb3102a4de2096c2c52665007607983a71cc6007418c831b226e05441fa83ff04de04b493d8ccd047a166c2cb8c6904f2379c5a0884d88563e041e98e248b37166c31091c2825b0c6c1d38319226e04b499c4151803a0e9c9c6412d81e60eac556823f0a5d0076079801d0c860e9c89b8313106a4bc401d8457025a03cc00e864307560e9c89b831308ae398c333862702a2179c12e916d28b5054631380f3074e0eaca3a826e825b461c137821523320b5200ec0f3074e20d41d5823f003a106409683130c8a488c311815104de179c33b8bae82a3191471d412d8c4a509c670401da8f208fc68d80f31cc6333433383130c8a49bc41a83ab05ea017400c849d09c60ffc9718de904de51c410a812d1db200746f38b410856496c4f18f5a803b054442688ff28c239d200cce9b003210ec00e40199d36006474451258cce17fca344de9906a00e4a0e80ac9a370c4c32280f31cc649bc1d594470d4e03cc13783a71cc6207c99992a500de00e42028fb925ba449485493791a3610dc1ec8de89d473a8c892547981e651e482f8bb322ba138aa3cc0f3075608fc90483a7267251d4137947787fe138aa3ac61f0b8a51ce684857b049621449d25455a57e3dda71dc5c528a9166e29685c50c56166c71d5471842a093c1258bcd05e5333e28d8535199d2ab61378271063241ac55682190c911a2e8f990c50d160a5a5d9c03b0322062c5f04b7188ca2eca4b8c6430b3e1c2484d86da92cb25945af496992d2118c232897092d32dc42388968a8df11c448e496592ca11ac5b2546d940a1194483546b97062df42358974a8ab))) (q (q (ReplayFast.packedGroup 6 0xa3614682bf9b360afc6448e48857f0acc1588e56851b2ee41468ebf057e391a968c6d725a1511e1568c72a8871014a0fc3a507e53c2610a92369b370ad415782b71d05365e6c98d970862366a14fc29f1e11507617682eb0dae4d220b2c29302ca0a42a0ac3ad07ea0e8a76bc9c9061223da147c105051d2a5676b8a9508ca249276bc46328dd2c561ce84569617073c0488f94927f16cc2da893e939f0d94171856e8d032c2c4e78b148933485c0b184988a4b14943408ed70a2e3b4a8dac02f23694fe61b1828e891f041c24753ed83ca065a9f5c32517992dc62388b709137118c44d5391a7220a429e6c68d06514ee64db847111e14ede365909496af16cc473433796ae0cda9aec11f26b94eae20d881ea3631bf42eb4f71936e024445d49e593ca3dc2894c2c527e9432689492749f6f3e8ca334d9d805600d46ce4f11954a2aac23989269be7433c6f94ec3814602a40104a3583f6311451a40e19f6e03848644af595ea2c4224cce35242e142424c4e21837e06dc0cb4e0787de0eb23e5c7cb075927de17082e3064f0c9c7b581ca93bb26c44d192e71359258e1c5924e909346c4195834312c50cde4fb833713b90aae7618e0710920f3471082ab1e211fe62da87f896af0d3c19a8b56a58b382496251a5819a46923e5c56f26b21b6a36cc6d90f954d9e131831aa22b04145e746378dae18da095c12b222928ae2da85b314553e8e2c88427087a0f347d1406980d20a3a7b6cf27079a382a710cf6d1c414d4e0c8818b0395302e0078c0aa403445490091211fc54d2e1cb898ca6732d745bb832f14154cce2148f8d0caa4dca758ceb11df93d8e5378efc9e1f14d421a4d4997824002247c48f0dce113c79c448f8ade4d6479c848f1a9121267608f0f05563d8a193c1cb064e2eba099c13305e5182e343860a908f05dc71e45258d02149428d8f9a8987211c26184c11509211e4dc84bf1355200642388488c9319244005319863246de7fa898c9287250c4aa833112893eb62378f7a9f2f2a94a0f8a72909321247cb84271f59183625993ea892b058c24a4543a36e150a270c4e11221150e1068f210c1a150a2c1c5b30b05272e59389cb067a2c1a97acde1079a39e2971d30b20b54b76188801ca5a31b7c37386eb1ac504260848292a5730c2c00e52b18a82144a052c60f014a1082599cb3308ca253a955d2d9189a0ab27d4c3cd07b23ea2717ca4712920c245894c83831e320a559c43307960f64717429b85360abc63e44f78af60c9427b8bce8c3318645598a46a54b4c6453f5295802a48f2946cacd10362b723b8c2450ee12bbe26189b285730ae45774e61950a130c4d54b79918a02444e042b985722de41a889ea85730d1c1a28a0c8543294450c429f853e0ae41508e60853f3a0c14f8f14931f263c7445287816a1ae2679c0cf039601fc0104c0380fe300a5e6c1011799242e679890b11f933ce1a28cf2a4f7294c52182f91241470e81083c8a32732041518cd0a31f29cc1a18aa492170d1c4855183917a22c419888ae8d2b0c9434a5153a7ea133a528ca511356023c4594c498e2231245e643a182720e827fcc2bd1e8d3f060ca90c0874303441d04f51916222841a488bc9e9b463c8c992469e33284478c8a489aeb3d347a88d7512d93d46183830316ed397e7e08e5f07ae0f647a84e5f9c2e0f5470942a7854e0afc72f4f4d948e2c64184894e9aeb0c144cc43c987923fe41ea8d7487933d147a883c91e993c661a889a496cb3c645b25135869a0cfc5b350d384ba1522864cd2d1f6d425e458878b116d40c680e87110bea19d41ff8be6a03b0ffc9ad4ff99e820f3c79e4fc19e8a3d041ed8e0e9ef74f3448b4f5ba8421702056c0ad25993cde300841a9d3717fc9f64e89843a144a51ac11d0d8117062e08a349cdb17bc8648973065e258a41cca1f1072288a6f4c6b50b4d02de05b8de7a0a61a9a6d9c3ff016213342d346958af61a5269bc91908e22a0a68fc4531691346e08282929993287441f8a1699170dc49d28e2698a3081c0964c47873e016a607c6db17821722556cb011f7120e62c38a188fdf1fbc73484411e8d02de05b883894ab2f042894a51812a024c4504a4da4664a343b98093252928fe1258a3f025a09ec1139415044902de9ad80b7149a2f9c9084a4d8bea02da4bfc97f204528fe1258c8a941f1b6c2a0865090f321e41d648b58c920bb2436d3071c452066a1f85a68fdf10f421f8e728d4b14ac2b245bfa3920dc62bb857b0de50db66079198821b043455691831d7905be9588b6281d7041414b40e181c203ac371414d864605ba086caad1f82283a05bd35b021a02dc95a814d0ce6184c31284e328b2190c2c486750e2a11bc48b84b506e20d1c352414da56a04340a68be7269505362a680b7021a4aac2ea881710321fbc3d0846f124e44ec1b888f1275e245a05bc0b7021a24840a7814b029a19cc31284e3154a190c33a8715255229cc96f8ff9068e35bc6cf414d8a9a02dc490814f029a2a840868a7f0b1616fc2ea88190f4221b49b3937f213e0db2436caa114fe162c55285a70dee4edc0778a731b321c546a68095136516fe550858b116e024c9fc85d486db379495440b7821a02dc33986130c4a138c95a86430cea1c541b694591d1211bc48b436da56a24845528a7303ae0db49af40b78a9a) (ReplayFast.packedGroup 6 0xc2c12f83f901de03941bb810525c6150c14b82850962134c9778f311b2637e44f18af8850b1a4c0b68f312185031616a84010106100c18c871d050a0a0417082e3025a039407a81cb0a5e171436d857b0d21020e20080ef182a039407a903f05be0b84171803f0396020c97480c5131941ee5318a87145a4b9c54c503f84b6100460a9011a73e26327dbc9eb20992ade55b894f03ae2c627d0c229044a15ec40e4f8f8af608a2783c1e1033a047408f8fb69c7338e47c783cd1f41376e04a81131bc12dee97785ab1d9903161cf80c495f3376c77093691e0d2bce2c58b7a956f07640ef8944939f3b644e78af28b872af455b8ab90b862b024e7ced91521272e1708c83039526fe5c090ed15f126f61c08b9b0b122e5a2d5c643244503162d580c4873726f41cd89bf139d1a5630486950db50cde19b89ca8ca312440a48b408a8b113c2a286070ca1401e5e8911a9fd7451c8a94fb781864d4a749d2e3258933ae12d93e0987330e47498cea9f6314bc7f54f6ba10240445794e538d121c3435c4e458b22518a319c673241a18ca6cad2550d561bca1aac3551c8935ce2ad934f131112466ca8d72810b02142488f6a9aaf1a2466e42d3883e0b4a68dd007207d016602c8020846f08dc6d4449189220f1a203c4ff080d320e04183231aae2eba4e1c1051a3526ee4e18c831375346e68d930b18990aa61548e5328bd3ea67db8f18891312249e34ac79f520f4c7c249bf958e0cd44df4ee7802a47ba76fce1b0a220af46fb4e3d96322af41a289d09c37386c948439b8736273a6fcc51b0a2e1454773414d810605326c9ce3d1dbe3ec40dd8fa4998708dc6fc423b8b1a08ea372c6e50d7131ee0e581051985059e0b38c7a91b3059c6c981d511b141ce5508a7f0b0e2a927fcc8b31172161c45e4cf386c605b46794dd3976642223cdc79b134107fe80b82e327e906e60dc81fe9b27059c63d896c94d30cb41a38a689ae7375c6e983d31b25350e89b8d729907512c9cc460d8c1a506263dc1dd1a8531369fc8c4c8ccf02c401e8c828bbf31ec2ef8563047e09c463d85df047e0d842b194328bbf3fe42ef8c7b047e508c20c86a90cc2199c29683610ade34249e48f9104d53f5e2b792b08bbf08fc63d8ff928461984333852d06c20c442ef8fd6a0df0ffc2d34ff998f641bc9118ff90c8610648398e63248650e2839cc7b20de488c32087091d0a3fe41898643083245dc1d69073099a50540f4812500a62d2440f507398f641bc5f39222a0df17c4800c23f0b4d3fe62f88c7b047e0c441384fb78f360d344dc4c7b98f63d7611f85f10a5a481a5cfcf5d11f92bbe26c84dd09be2e7a1c6c38d15de2a927d1c1bd1c613e7e30f91c89e67196c8934f17884e394276ec2ed05f5043e856810e9daf3fd49794b59a31e290a4b0cb5908ca2582680c22d27c201fc680478b96221e2c5914ec59dae291a59ccec5167212fc5914ec5896612d45934ebf9e2e0b5a63dc5f102bd2d3e2f58c7a93d327a419a8b4e9d5b3b042138ec49c1b4bd473a42af855e3fe22cec3650b3934f637b8d3c85370a6c8c94cc38106473a58ac16319852b2e1868f9e837708d40dd4327864e2b2a325c64b1629380e3898bf09a1b0d846864d9784862fe269fc0a723f509562bb82548d93127440a43218d920c82648c0a720dd105e28184168b3b1c2c2ce4c8980fa3ab25a9c1d7225527ae1398eb0893312642818e348db34c8436c49db9d7e291a36cc6d926092706134817d02f6377a3cdc34f0696288a1cdc34b137a0ccc4ed4327867e0ccc1a68b5284d3399c79981791c190946128834b06822b4a128c9c1067e27aa0afc32702be0a6411f8e930b4e1a5c61c83ed073602c43cd887d20a60fd49fb9201058a417c6af8fe320c208441359001249a1ab413482511a6d09a6058826914311e6e11f839b064e417c3cd840526960eb22f1d0cd21b50e6e11f85a7064e0fb4387836102be078c2f1907b04d615741cd8525899a10121cdd0731f720e5c1cd935c86ab10f49bd42519f6e3e8c72284fb0462094470193731c5109a62928fb71f46391491e8245063a09a401181f70eca1dac7ec879306aa32240488d971a7e380a644c8c708e2224a507c09114310c9e193823f0b4e057c27bc87d19120b5222ac45503950c9e0af8a0f047e09c418585a70e1e15cc8c582d50f3630e41358375049e093427b9115064e1aec1108c9124e6207a758c4f70db5283e16b815e84a309447d1843d084e332c76e42519d623914999946482bf09440af812487db08fc1384327875a10141f68397141d094611f8c390b4e0c9c43e827106c207a4829831704d6207c307841b0842151c12881069913183c40f4327847e169c61c8787055a0a34202831706360b84171870f06c209ac1ba85c701a60c9a4e7c9bd160a4d0c55b487d8e1a131c43e425584aa42020afc23f02be273c01e8fbb024d273e11f815f1f7630e42d382710e1e41ec1dac421103d057e11f85a7099a08fc2d382710e1e078c1da815f1872273c7e4863720c2322420249cf8b4e09c4a0783170e1e389460589cf228e48f24e7c9cf05c2420c9a94ebf925611cc55e415f847e3afc18d81e317fa065c0af923c9d7f08fc6cdc9130b4d32269a2898c8d833ef47e49093033907ee0fd8c450d812ee6829935a960f2c9c5888331160d)) (q (ReplayFast.packedGroup 6 0x256605480a3032a50240d0829f054f0a9c9938e7290e74ff44c646e58dca14a4a0785c08f470f9c1d646e580b6492c29486dda81e448a294c23f00b63394266935a8a4b44c476c43718d7e4d4c7df86e480b708f402d41c18dae506a08fc31b0f460c6202dc05b0a5214ac0e0811f06e2407c12d85030a0213341d28525045a302c8a7943c8a4b407c26686890d721b5ca1e437180b614a42fa852b25fe047c1d286dd0a49070602d85010a5207042fa852b203e157497f84cd1c42510a0e0d2891a7e33aa08fc56100b70eac2fa823f06e2477c0e085650a7a4bf402d86dd281e09bc1268217023e149680f855d0a49047e97e856504ee401c374811f023a3f248704525a81e09bc7dc85248dbb17d48ef8277099a1b7480f855d080a0fcc7dc8959225a09ba1b8c5f50382159429e853b17a2133458a943c838308fc384805b10e6070406b825b1b26189430e91b9181647e41b88363043a1a2452a43718cd235bc1168ced06e233446408ce305462be2439d40f04b24ebc3348c0b19ba44b487e41c18bea477c439405b8382016c50a80f3047e364c3348970942b08fc01f805b0e12070476c8e21142a07849448d3f20ca3e9c67590e106e24a1a50ac05b142a016c0e08970942b19a46c949718bea503c439c26f0432093c2ad8ca080b73b6471094350bea13342b2906d25fa14f41d5855d007e0fcc02d90ad251210120e0c1c12645206635886ab0c4a2f042b247cba13e3382374c6b10d5617fc52a46dda00e0b2c0cf86b10d5640a232ec7010cb91b6680d93aa8d77010c34946b7a4ae1ab696691888c6b302c116426d8b8a09b22cfd17b20c21a0c35b454581fa31ba1dac22b044a141c2bb836710e50ba60178cb90e390aae2d98f608187132c343870f0d75007e00f85df018505ae68f81ca818717c429685290ce6057c00fc0f3016e17c429685290b4e100400f922326b5007e2f885a71c4a007c15580c312e2193c18c40c38be2169c07a80e51c4a0fe40798529075a331c0e58401018614b428084ff10f2003400b86910c6e33cc268401f855603cc29480b70be2169c07783b501ca097c1fc9321075a0c2c18881e706c214b400f86ad287630e46638545073e072c174924902d50ed66fc803e85d317c42d3852d01860aac07980b704be0fe499080e5003e1004268401f8e1e0c2c0f38361003e445474982d4855703cc294852d055617c42d386b305ce0ba42cf83170186039407a83b504be0d8435684010f96193c17194468b3f0b9c294852d055617c42d386b305d20d8482e8643091f100427143b586c237e437442e986363a1418942ab85ce0aac294852d284e17c440c42ab8a5a0aac28185290be20d840f3831706ee097c07280f309fe0fe41d685a70db21524247863702123b5a155d18b0be214a4173831b0626191482e40c38a02030c0b0869081870aac06191671b350b9e07980b6855703bc6cd40c39b3603bc6cd80e50be2169c2658d9b076a4a240618c0b0a5214b4266850320c2167c84e81e103960aac1398bd4855714a429684cd0996140c830859f0dc6302c50a91b90d5a1acc373905505ce4abc3c38b7b23120cfc15542e785d218d2061c5f10b4e366c1da9289023a047c06185290a5a1334265850320c2167c84e80f305cd167e37581c70dba4e0a173c5a70b3e4a2408e86ad0d660784a1d8f0705ce3d5405b42e7a17e0b3c1738319252a415285fc2e922290ed62f885a7099614b428183b4a13b366c2f8852d0a0603bc84e85a7099642fc1dac18b02ba0ed285fd40f1d264a2284ecd9b01e602dc749819e9b37177c2f88d9a93ef047c01f410993ee042278bc6b524593b3e767843f1e2d3b3e767842b1c951776385852b0d5216642ee8c9714a9424e2f49042a0ab2f1c82a5089890612da840c3b10e821f1c84e503f87624272809c6f70b0e3eca7e7c5b325913d8605f81d506124cbc657ccaf0f3e1d1c3e6929b01b53d6e2b893509d273a4c1888f4f88024d6a74dc8f1122a0ce44864e9386c237e40f3812701ca1b8a722cdf903ce0d847e34e11899a04926fcce111bf138b67c786da9c23003c131825f001a10041fc8e110746141c1144e1184c60ddc12f8361001e4c6c7c786db0c864d6a6fcc03b04c6097c0078403075a3844131803b08060d841d6825f07f2003c6fc4e1184ee08a26fcc2290af635ca23cc4792025303e2ba8c0e9bb329ac48c83031475364e84f8cdc9ab71bcc74d4ced9eb6448a610c031247643924bccde32429077e0ef8b6103ae25e20efc1df1bb130565b0897906062c8a606cd5b23c6308257ccc0d190233e48d781bb19d92bce7e78f41084e3d3a4f1c107217d20e626491568e3b00bc0fa4693805246822c8c5131c22491a2a1c04901a9134e266906e87fb43047e09156850b16447228e2c82ff07948a5416f839e02440bf414d82de163457940c793c620e2041c08303c203bc9448fa702c60534200830b018d053604180ef2512058c76c8e2103c20c641bb814d050a167c35c84b70dbe4e0a142d28923ee067a0a6c08301de078418c825f06ee100c1fe8e92818f029498c40c58fc2203a041c083050a0c2c09682850616031435f8401018e0b5414182e101ea072c0a6848526310a1606286bf08020c643879148820b3be45268f60818b100404182990806035c16a80c503ce) (ReplayFast.packedGroup 6 0xeac75280f3116a3a9c2ef894310061dbc146926c92870eac75280f3116a3a9c2ef8e730cb632ac4a148b5916a244c72b48b581e6395c8b482a5079637b445a8e9892870e9c74848c3a7be1f0a45ac03918fd1aee72e88b51d1e00a490287670e46146c29a8afd08e21aea45ace5d045e22d44618ded046a3a9c2f88e8f149a402c8d548c3845e250a45ac22f1cba22d44618ded12872024753891384663a0a404c5f11011230e28d80290126323a45ac22f0b96162c75388091bda21261188e829013169c0778d970bbe244a37ac5df1ce501a60d09391218a01a2359c571090249cc7c1801b08420fac28186b30bda465a35bd2e523e60fcc36f93e28c2321244a145598c8e184222fc47b04d5107e0ca86be85d741b413b88b482ff149c404406fa0be01b601d80f300de0bac712806d02fd0bae01d823d083e03cc7e4906b106a0e9c22f86b70ab24e5417546b7847a43ac315c259045915667e6823d047e107c079906b106a0e9c22f8fc90c5609bc11683f707fe05849fa8329078a45ec2ac881508b23f12315c23d047e107c079906b074e117c12e821501e620d4116824f083e3f248358d6f05d60e9c7de83ab0c560fd41f9855d0dea44149f788130d6d1bd6931845920ae204c72f8fc48c57107c7e480f320d635bc1758835078a101440a9121149e45ec579445f847a3f247de823f043215f42bb821d0c5609bc1f988151ade0ffc1758a4f0e7505fe01d80f300de013c41a906b083e3f2402e88c3025a05fc2b982231ade0bac37a417f918609c41fb8fc9045605fc0b0939505d64fd4194917b0dbe117c2f88e97149e043456d48c3a1d618ac11546f59f7a09cc580822b07e620542bd862b04e2293c08693d1159a230c56c930f15c118ae2868501281e314c315441f883e03cc8ef8bb2883f100c41a8bb306ce1bac1b18e2502ca08b4280850d275a18aa19dd29704ca1bd2196cd43083d0c9e193833b163a2b041968b0e86771a5c55a833b068e2c12256ca55154a12b453f4a558942127a50dc07f04aa3e3c4c445598ab2415a304c24f268d115622a86da821318240844a15942a08d41198e00942b3be41188e0492e308c415190ce913b0d741ac8ac2904b0a34523477b822a045c4d246a3897e1a8a3a5ca69252519be20188ad01260994508464d8c82193418b45a38dae0b8c62644ff8e2a0c3ca1641c3847e18946c98ce4834b18943bd41438e12504a04cc24b047a3cc2032c00700be1d2a000c89d028e209400040559e463acc02a8f2b034a1db439e87350286035c07980ef1b6a382c03282351e4a32a404c41439d663c8c02a8f2b02860a9470541439e46484c01e8a5480ab17c402a8e0b01de050a02acf23011206943b687ab0eca3f6402a8eed047e090479481c31e1a25c46da927524663db41228f30838708fc75982f503863c541678231142109062b9823f2125070e17a8eaa834b06940e18e0b1e2a03bc75982331e5617c40a141c3942a06967598d391e45050e1208b3d0162451c2d3412980721ffa04cce0b1d663c9c7b6809881c7017405b409780fa4cfa02ac24b1d66025c11780551b6a48e4705823f1e560694079906b0285015604b822f00aa3ca4759812924f21d9439090e701c611ac8b84143855a433c79140f18a36286c93c40e38a360114349409781e236d402680e31cca050c7058af91d660154794851b23fe3c54156883502ee035c04b40e381c636d4078c0551e523acc2a48f2501e249e4963876701ae19ba078c143142a382a071c1c319be00ec83580f101c5070e16a82990286382c57c80551e523acc5998db5009a42dc835820b025a13fc28380d708064ae413d937f0b462c5479581a503852cce14c80551e523acc5bd80d716652dee14c80551e523acc27587670cdf1c8c3374b33a01e04a258aceb3046a435c795466f80aa3ca4759851b0a923c9465a826a82872fe466f81431d560ab40c78189025a3a4c79082e50ccd050e0b88143031221ba106c6450cdd050e91c8db500aa3ca475984eb0ece1c8c78a80890a36399416a820d028615245128a111e4a08cc80791d51af247b2106ceb30066146c275874b0eda001c39a80668253152479240558a7e08340948055025a0c2c16740558252015470590b5002e0b5451a92f68253015470590b5002e17d47918fb514aa07ec0944a55887e399202ad0b500aa14fc1068cdf14aa069479585eb227a068c11f943295f301d460f8f2694ab285475991691e45285675982311e2925c607985de92b325641a78349147125664d283431351235e33f833d209514a65c4801b07d505964ac86e50a52503c11f805b099a059404480a70152028c50a913127b62be424e84cb2312447c3c392af20423cbc1958a550dd6334c81892a7080a0e5c7038d4300ba451c40d897111ad2956266883314a92be687f92f128122be420a9189223e470a57cc39f004129568188404942b285436b8959047e43fc0b286e5204a4e840ca8870942b016c266920d131925c67e8888282cb1b9411f805b099a059487f920d0d6f397c8c4416592b21b94294940f047e016c266849d0d561adc90686230c3a3e646f286430c8205949bc84e5228e44cc40d8b3309ca0cac4b046b78dca08fc26686b692b31b94294823f00b6133435f901f038219bc4c68787231221cc4ac92572599))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7414d81ba86f701c40f981ed001202241b38363235a30341bd91b283df14640f7927522d21eb46428c3f19261cfc03a940683df2f245e98bc303de2f721bdc07123a6311429a8653224d0d966228bed1aa633e20f6c361003a01c40e3822f03e634cc004836706c602248d681ed181a0d9464d8d111ab207bc635436580e207cc004808906ce0d8c8d68c0d006208bc62285351e6645a464041ef82ee0ba20f6c089181a00c46228361003a07b467c81ef1b0507b61b0801d006231140f68d1119c607be29a8f3283db0d8400e83631ade311414d81ef03da476464d8d5919ee42ac17482db0d2e05c419e842e83df433c63e41ed988a14d4018837b03da25c464980750ad60e244138c210f4a0cf43d787f503de0ee42fc8c9508ee4182004d071001107ce11781c700e231141b281f313ae00dc8388c111862302461a8c3b057a14d42fd915523ad0d96117807106c60d9c04491ad181a0d940388089181a00c48b48c93190a328c2b5869886cb32746c490591a25071e1b281c70dd640c48ef83a508021174271436580e2175c1b28361063219a421e8ca28baf175c8388009187610f403845d7939e21b48bf8bd3046201c42eb8437084e2f0c5f48be322d245ec1e6848117b9273e436807122fe10f45f9486d80e231141b383611c4a08bc0bf80d722f9211e29f886c8ceb2f0433a4833803a0dd45f0477d87ce40b2045c3ff17a1020e8d980828017022c02f800a82f71df40bd81791c391df64238f728e9b078c0cb45d7887e01c22b7c3ff25dd151602790048a6f15c4901452989023e0c294450581e620d224fc0430056323c2c5903a85cb0b9479042dd9c42273a12bc2dd0ef9079e201826304be0fe40f3825708de248c486890f12361c0c515858b0bae20343bc90ec84af079c109c46f1231051e9668491028e2d020f3c26301e602dc109840101ca03bc1318e451486248450e8a7f03ce26cc1a58dda83cf100453f80ef01ca084c1bb8e4507f2097c0f38257033e065c24e816320f5084e1098f4e884712cc24f43cfa4a2162437b9068846f363411b8dac85b303cc17a80b684ff39041188ee284af35347498bfc84270c4467341239c3619446fb8b410576244208dc0f304c602da07bd0672445008e28980b50ade1af2003c12307960f4c7148ad902460f2c01e8e8b000e11047cd400795b6048c1e5853702460f2c56c803d1d16001c2158f8c800f048c1e58adb079e2b6401e80390022008c00682d901de003c7458dd515f214840fc876d0e9a001c3b488070e6a1d943d78149023605c407b8505000a3fda07bce8b1baa07e43b6874d0292046c0b88545016233348e684850e6a1d943c1807109de131c07b8f43058e09fc7af8e6d06224fdc12c91db04263d8a07bc483090a01c42118f7d08a2113c0e586db106603541c882571df9001e00380f71e3e0b1c8de8f4285b303bc56d812307960b6429bc2331ebd0b6609183cb15b62b64011803d1d162be401c8dd50a4207e43b6874d05b23c7c07b8149023605c457e427f9e3e0c7413f85fd1f1a4fd48e642d995b22b6c09183cb002200f47458af9007237543028fcb05b23d0c0a3823d12550b6609183cb15b2008c56d8521079e004401e8e8b15f207e43b282d91fb200e46ea807123d60b8477e80430a6e08047be824520ea334c57ec23d01612be615d8f5e8b1f32f480145058ad6135c268869708ee163c1dd85cb0a09153e03d854e95c303fc97b43cf82460f3c1e58f9295b7048c1e58ed2958f47847fa82928247048c719857f158d151627686b109ad048e7c283d51f4a048c21f8e948247356401e8195024603fe07f85451a592b660779212959b06547f18fc0882f143420b4ac19ad233f2304c5770c11236601583908ccf41c4333423b86a208ea2d1c6e70b4504a607481288dcb0bd437243bf819a0efa0b3c8d909d2059a3ffc7ff156b100c4e040ab807a02ac534c18f20e2301a52ac2992555099e84582668ab314ac71340e1a0e20382284c5090ab1242e2958c8a91e7242c4794a51847e41ba0dcc1b9160d0cce19990b88fc70c340f843e3817e05641d8816f0ea21f1c3ef83e30d961f8a507ca511342283c4554897839a073c0e88896938308fc00f939692b3256453c8a49068226e2134c9c104d2384c0bb8e6e949b11bc53f49138ab6316a45ac23d21051aee35d87050df62e6235dcb630dee2d9a349d1a309021434040842124ca041a078c0f11d4e3a3c72b8693054a37b2349c6bb1cae0eac6d28e8f0d2603c47538e83046634e41d287650eda3a4439087350f5629348df46bb9d4a1aec6d280e7101300e490946bb9cae03c47538e8f14aa244c748842722d23a7c1e58ea3167e3a62349ce8f006e395a2b6c51914d103c611f86bb01e603c463a8693208615b405b46938d7603bc6f680f31b4a395c3498ea48deb090c40446bb8d761bd4424c2f5047e02da35dc23f11691a4e28d86bb27b23a44424869294ab145452a4a69a076001480440f18be23a9c5348da50b9617d47528e570d764f64748891301e129a61d38e911cae3a3c01b83ab1d4a146c2e591d510061dbc902822f116929564898693808a00a434981f521ce1d9423593ba949b011474782a5084e4a746f68e9f1d46119474c8481071e01f41f083c28b4b007c2d24943931202da45ace8f1cae) (ReplayFast.packedGroup 6 0x90c06142418e264c0a061c0ef0be2030c0fac0890afe365c2d381af8da2136c0d381af0d8e1364266874f176a3e5447640c38be232c42d380b1018609c2032c5f1138100060fa8d8b0002358411f82be800307d46c5800104823612000cabf187a07d46c5800102522fd2000cca51a82149c55f8c3d03ea362c55a8d970ffe177c0b8803d19fe03c415a91bd00ca000255fcca51a82149c743485589be13641ff83f7047e2b8a0fac1f519491ed628f919083eb1ed46a081f50eca03bc3d783b31ac21db43d5927707aa35fc3498855103d208e26f84dd23950ece1e593c083eb0ecc0148521104607d21d9cbf507661ed661e82a51a810e5629984df09ba011c0fa87b50729230e26f88c3076d0ece6a083b31ac200e4074823d18fd0ece26f84db0ad60f2c1d987af0f4a49da411c2331a31081616d829d0409095e12e88228493095c12441a38b82068c89149c79b1a36ac1ec8dac8b1b271c55f8b250b1a2cea5eaceb707b23af22a7c03d032a153a0cbc23d285e065a5e9c51107a60f642148f8085433b941504bcf9e0a019a5e6c7a127451056010841518bd2f2637b90ba9787162484a4bc1942a37ba2a5d0ff0a96008a294c9a103a2073c4604009801214a2172c00905c919d600486748047002401149138012244a349c0090d2520ce004883281ff002407f40eb801203aa359c0090d6511560048454976700247e34baf801249a20b5c00902d52e7e00490888dd300243744b9980123c5a2eec0090bb920660048818971f00246074b898012356a16ec00905b92dee0048fb6939700244e54109801204224f1c00913c52d9e0048c82938700244e1469580121a525a4c0091b292cfe0048d72966700246e94b1d80123f5a58ac00918f527ae00489ea961f00247584b0780123402582c0091a912bfe004935294ab002452a4af980124452570c0091e6d2b6e0048cd28ab300242ac4ad980123ce2515c009175d286e0048bb2921700244854a1380122e224ebc0092891273e0048b488aeb00242ba4989801250da347c0090d1d12de00484b6928f00246b149438012416a4a0c0091a1123fe0048c96912f002460d486d801231ba067c009019d209e0048bda8a8300242a045e18012178227cc00909f1208e0048bd887d700241f548098012284a3fcc009179d1bbe00486ee80f3002403c4601801218022ffc0090bfd1fd60048bc08f9300245c741078012041a3d3c00913111dc60048f888de7002437946e380121b8a36dc0090db5072e00481ca8e7f002469246eb8012062483f818f019d16fe00485be8d33002498586008bf70cd407145d78012300c11645a380763f6a2c8c209025912b60ed85b3017e32bc4414423884612b454c456d8012250a1f8c5731d390c560048ae0851f20d49a041ed801206fc1268f6a819307b418a80c903da093c14740c9801207b418a8101058a168c2eb86090cd616441f881b3036a0dd413780c902490fc600481ed062a040416285a30bae18242bb866b0b224d641f88d430ada31ec16291b915fd0c56004866b058a26245e68689062915b617082df25a6250218ac009058a04042d18ac1179a07fc34a41ed80120b1408085a30bf20c5417081ed0ada16442fd8bd104ee48dc19283230db6072c1f893468bf700242f293eb171d15b616281010b4617e418a81ed26ce17cc1bb8bd11e1209ba18ac2c50ada0ddc18a41ed80120b844e58c03210609340f685f304ed17e61ba831a8baf00242f28c48851f0024162812d14360c3c1ba8e45051e4ea41354591801208541278bcc8adb255c56085e517a115261a5849f8226038a217c51b1e1d0ee631086290a250dee0b8811511fe251a1b2c2a3245d0a8600491250c5d038e73a80998132367c1b282a11d02392415288091bc10266724802b05423a0428f80e31cfe0a941bd809924ea1e943d687a70e423f6439b8723085e39dc9ec8e591dd2127c91986f1017a413c0ea90cb01b502661508e8106f608bc0718e7f054a378428f83cb0b1639e404c8f310ee23962071c5490772038a2a4c5f507720d941508e8104d609c4125824f06ee39641bd82a51bc2152414c8311199606ec2c58471154d15268ca80090a5619a484385ff04ee164223bc00927690ee6117837b80120a847409169084e0a941ea83cb1cf6378473e86931cf10d961508e8101ae0d941178e750a3e39240798d9f06f6208c73b437b81e6367c1b2825b1c9239d411780d70a9205fc72c436586ca0a8474080ef1bc20f6473a4365943203bc6f082a11d0208d472442a18dea0a8411f8e0d057f007c29b42a186ca367c37a82bf033e378411f80f305410afe1dc8e751c9208fc66582bf0ae616a21b2c3650dea37821b2ce49048239fc73a805d047e17c41b28e7d07ae45a41bd91ab1cb22ad47f443658be239d411f8de906c910be8b891bf08d647b21bdcd9f06f639646a983b986ce399a1bdc22f01ae17c47f44367956a177a1b2c43d01e10d8e09681e704d50d864da808f143d0a6e25787c883e70d7c3fc41ef8bce4d620f6c00904aa38b20e4c8f1023224420e3c02910a506ee2908a6e80e3225c95b8b9e8013002411f8e24801338940e381f3037601c46c1822f0012072464d41bb83da07cc117807106c60d9c1b08009011246b4606837b20620d940f7826f1ade035c2b68bc917a6)) (q (ReplayFast.packedGroup 6 0x493409289f127260a64047832c826b137c26d8b7f12ea000430986cd0356131c2648b85024a04d44f843bd80ea10e400083cd07b20f5c6ae81991aa90cb68678c86826b0b2c5a9905314d504ae1de83f5077a1574890832d0002125c9fa812b077a2e2c16590530222184c36684df0356069c36385a9026a279c5b68b4d0eb116a600086130d9a137c0d581a70d8e24044c38e6d0eb104d61de8135025614745c584df170a000409a812b0a3a184c36684df03562d4c4f84497824a00041de84cd1dca302c1e243bd826a04ac28e84df09b20ef45c0448b886e33d21dec3e707d204d4095851d0e4e00041de917b09160efc8c486430de64bc401d87a2877b0f9c09a812b0a3a1c9c26d84d908ae500422c86df037a125c2d4412b800215c41de852d0256180c71a917b0916251c7c885a1847e4bea095c001026a04ac1fb84a9847e3d6a1dec52d0d5e17b42d0412b8ae214b40958e9c826b165c1fa8597000247a403a843909b6137426c8135170e2eac1ec83bd07ee361c25441358b2e0f9c1f4800123d201d421c813528021b5c5cc851507b246222b9c57101864fea2b3c33d0eb114562548074865b01d421c800109ba13647e6832d23d249042cb83e707ea30b45c383d90953109c6b8432d80023f346b79395001e0b2430285151c6a193c2b384a900023f346b79395001e0b2428a8567065a4cfc28e84df09b22e022b3c0011f9a18146b7851520fa38d228ec07508720f641eb8d7a8a2b136c26e84d922c214541f383f5185a2eaa28ac4df09b613747fa8b9c89530f147758574890f00149e143db812223b203ac00107b60fdc2b9819900ea34ea0ccc6b5200101d621c807518aa159c243819907b60fdc2b98515072e000428e81350c8610e403a8c550ace121c0cc83db07ee15cc28a839709b6136425485a9976e11c44c8451582e200b426d84d9171a2e442658b95200234ec21585891a5214542408d228ae7159c21c8075033e121a1edc199087201d462a84df09b215cc5c084d909be136c5d18405018634ec1ed851d1a5e12042158d288ae710e403a8567090e136c26c819909be2e8c0b19288833310e403a8567090e137c26d83f507fe13345288d3b03322e945bf8587174d121e62a84df090e0fd420083ff0b5215cc4f845a989be136c2b988a713f627fc04989a1047e34ec1ed85871a5e131c501448789be1364243857313f9121e26c84870ae627d2243c3f907ee000426d84d90ae6281c4548a090126268411f8d3b07b614742c38d2f07d20ef42438a0d0d621b6c4a38d05229e323415d89d08acf10e426e84d90ace16a45028aef07f22e1c04888e88b53137c26e840107ea27e45be809111c9159e26f84db09ba159c2d483f509922e722d4c4db09ba13645d58aef09960fdc5c38bb120024f745d6456780ea159c69741998992058c0f281988ae705dc68244a9800210ac69486030902147469d852d22f23eac254806a8acf12740cf4515a77e3fcc8cf444f8f6e1cdc0228ff686cb08c415d923080eb10e403a844f06ca32341188d0486cb0e9c5eb83650b55113e3b287af089e32a469144d38a5a21546d843d18002137426c8299059633a4646865b029e13ac3ee847480eb347400084d30a5613d43db876f07a234ec03a85e91a4615c48cb8d870d521abc3fa8eaf27a604ac1f488fe89eb208c1d58bd687a343cc6464365a4f2323203ac0010f661ef43db876f09be136c03a93bf07760f4427a85671a5e49042d48c8d1a0a3364117836489a734d48d387b30f7a00042278d23075a134c69d823f01863d6a269cd350a2a32340178235072a4884659444f8002137c9df83b707a234ec69783f18a5a1ad41f84439983215cc60e843917f6000426f84d9086e109c6178c29220a180c8bd845123ce308c2278763024a30dc57f84c909a5113e21b8c2f084e30a42b98c1d089e1f0c3b78299180249b41d28c328ae710e45fd80010e461ecc3de8437084e30bc614860323ce308c1d98c370a5a1ad48bc87630ae643c41658b4e8e4710e45fd8723104630149108bbe889f10e45fd8001220a180c8bd844f23ce120c61183b3186e14b435a8b1d0bda43c2269c3cb07de2e02208c5fd01f6104221cc43f1831007e87a84ed0db50006000801f09a610e4697404b80960124534401f8002134c00f844118a91eee691856b0775007e3dd9331003d1eee00084d30f7510c611e8bf886b72f146388c5d10460f2c001401f86b630641ad801f186e30042188c290e56308c2b583cb07661ebc40287fe886310c400047ff86b6007c61b80011ad6304a3ddc4291a511c9e26e84d9170d1c8e26f84dd259514761e983d91a450d6e269801f1a76134c000851d0b56137c26e8d1d1a6a0eac5eb8045071e1edc3b78025191a0d6c68245ab874a34d228ec4d30002137c32a851d088210a421c8c551a5234bc2d58d23076e1eec391882927b232ca2d5c3e727d2514c8f3451d8002134c68e86550a3a469c29987268b4f286c82f44d3887a0002061c4df09b2100c42a83f707fe2e0404988e6803f000421e823f003e030c2f492068187030c60c823f0002137c69a86550b4e10041fa84d30bbe19cc5728a01012a2e0a2d3c23f09b2169c2ef867315da23bc0498b928b4f08fc26f84d908060fe42d38aef0b562ea215fc4df09b210041fc8a868187) (ReplayFast.packedGroup 6 0x2c40a7874f01a2260a074c09909be13640748437026a0f2c5c040e98006316426e84d907ce0e5c62e83cb170d037e94e87b90765033600183a718b1026604c842718c5026603a8427086e153c6b34003819a0e2c1d680cd00ea000c0748c6d013235b406f9331086e35da001c0df234e1c843fe853301d2026403a80010006318c907843719e248ac6b3400381be03a40018c4100ea4cc421b8c9880070004301807501be469c3db876f0a3203a401b84370a0a3ffc11781f905323c6c63381350ec6000c03a90471af503a621f80df819a026403a8d291a6a469c3db876f00f6037c9988c5501d22f5c7ff8129045e34146468ed5248903a603a80cd1a6a469c04c8d2901be4cc42278c5481bf033469a80991a5201d469780df17ae10ec62a803d07a243da06fc07500f6026469480e9268203b462a804b01bd03b60668d3500ea01ec0768cb31ffe08bc646851b00660e52076d23900e9033606680ed075605e45f78d3b10461edc3b781a7035608bc000910b19f6327c6138d14834f01d40778d3b00ea1dd401e81aa82f303b403a80890bd605e411f918d057e06bc05840cd81da02646b885eb019a05e6254800081db0eac076413580ea31743498c6681db0004295809901da34a45eb8603026a34bc2df919d0c6217d440c413580ea208c03d87b70e6e02646948075000210ec0778c55026a32348858cb300520e4467440ed8132000c0768437034d03b6001851f0afe02641c580750002208c39087a50fca0f540768d511ace10fc03e92852272318c7e086f3007a100462b898c81db07d429f80010a5601d43018513087e05e4000860300ea3554633807d0af200f471a917b026a105424680ed112d07d641187b70e6e01d400081fb087e090c34981f48487208c21f87b70e6e00041ad8cbb2216236467741fb90461edc39b809900ea00046b38cbf087e2364631922b19e107d66338cc52216236424541a780ea2f945f5869317bd05e6349933106b504d601e8103218207ec057400389be137428f83cb0766000c3d7838f0f4a4af2066c07501de02246b88d970be206bc80040c380ea0004077852d048617c429b81f48133109c03a8001084a10ac62a80c3082234bc04c8cd881871f443d88427234e13d469a409985924c3203ac1a70002030c09a809909de05e40668075087e318a0d3c42700e905e6240808113c504d6066812b00e9030e0668075018604ae21f843718cd030e04c812b098e13b406680750872000406183cd277e1ebc3d2923f087e109c09a8c630a5617d42418b89267a10e40668c7111863102095c099087201d426f84db01860f341fa8b7e8187033409580748133136c26c80c30132281c26f8ba308720fe41ed8b8c8133026426c8a7e813310e40bc809500ea0f6404c80cd034e0cb463881771a290cb62698000834f10e403a83cd019a31740bb8d0a82f310e403a84d9018627d41ec8099019a00040bc83bd033212041f841798186136426f83f713f9026606184390132100c1fb84df09b227f45c0809111cd026604c822f02f2136406189f5090e0334627417980020cb47ad851c813302641fc80c3019a01d421c84df09b227f45c0898307ae045463340998132030c21c84d902f208fc28e81a713e905e65bc8adc8133030c21c807509b20f644fa8487013205e46874099819a026403a4487819a10e40bb817d18cd069e066843918e205e46bd4135819a01d421f8c6c818703340cf80c3000204d406680750872136c26c81a7171a0f640d5c43f18e1069e06183f7093a05c403a84390002184c36886cd09ba136426581a7077a2e1c5c88b95072e06ac6ae85d30a323a1a0d5c43900ea00c426f84dd0a3e1ed42c48e870f4a30842438d44834f132c06183f702e2033421c80750062137c26e84d907ce120428a851f07b21ed457587a5045e1c846108005071e31642198d468187033403a843909be136c26c8ba3034e2e041ec80c30902132c0d583f1a7e231c20d5c4390ae60002061c4df09b22e0426d8ba302c6033421c851d1d96030c20241a789b2137c066807508722e041e6812b887e3172066c0750872000409580cd079a0f6419683f11ab904d635a80d187ee4002066c0010926180c71a8497026a04ac26f84d91702034406690990e9e069c3018fab0c5204920d3c1bf09be13645c08111872e0fca066c13509b2125c09580d10d8a2d5408880010c261b340d581a70d8e2e542b380010926180c068813509b2137c5c08e35092e04ac85886e1092a03341f944958002124c3018e35026a137c26c83971701034609a84d909be2e0400084930c0638d424a84d7019a000424986031c6a04d426f84d91702125c24a84d702562bfc228813b1f720fcc7e68fab27ea46243138c0b265903360e280d1019a0fbc83f806b0c5d12562498497090604d426c84df170200043018e3502561ad4358874f092a1b6c3219188892b3eac8a281248927125c09a812b022200043938493092a1aac24d81bd09b2137c5c0839708b11256088812b026a125c26c849309be2e0439384d7072e1ada249d0c509b22d5400086130d9a06ac0d386c7092612545ca85678ace27d224bc4db09b204d426f8ba302560fdc1de8b8c865b01d421c83cd07ae355209ac12b00ea10e426f84db07ea0ffc20083bd16fe237409a86c52242))) (q (q (ReplayFast.packedGroup 6 0x1b94173402785ea503c37282708047008c26682f5099621cc0f6402383f602840f682f5281e1b94114812d04e21c2c2de86db0d06009c35f80170c520bb41048022804f08a438585bd0db6503c2ce812b004e3f22114d0ff1eba18da0fdc2f50db9028617a940f22462ad40f682f50dca133405084cb10e507d635586b10db502860f0940f277a1afc87f931503ea0bc41778d6f033e314405041f5826e47020f6c2f5281e204a0e4c38b1f71071648a82fd149504864e7881e80a74a140f6401da062014c13285f5003901d63bd81c880a717d402983ad0806517200ec01d00a60eb202bc053080602241fb83ff20620bd42ef8057016217dc13290d304ba0c6c18c807528260b1c8084075a3123c4490c80752212138a03ac9a724be425c81189a914da44fc53c405780ae099481883ff00a60c6486980750a8e263203ac05700a640c4132831b06320ffc1418ec3073e263202bc5f70bce100c7dd903107fe014c02b8261131a0c647fa864f1e9a180480b842080af40c42fb83f700f6100c6b280570746141c8b24057825a0dd42018d6501aa015c548917280af06f4663813b16f5014e2018053007a0fdc02b8cbd1a5a3c7441d81212759015e1fb8053007a063c0c480ff019e20ec9d682cb00ae07145d940578806095c333405380a6100c008921280a7014c02b840315fa01ec010871101520fdc78e883b275a01d47728cad248e08a41d185bd04c2092c18986db064a151a02bc0530e220e941fb83ff1e3a4844336936b0c3e189c7c8894100ae133c86e839d09c5015e271839d21ba0fac00c405388061c4402b8053197a2b6c8ab839f09c507ce6cc8d8d046636420f6c6db21ba284a0d8cddd1caa0f4c72741af805236820d5c6230c3a17146f241a78c1e44320d1caad04d503060f388ad122207540608a4504c219bc51280bd034628f42db90db214e1d020d1c0c107f62912060c4cd1492030499b8a2504b2069c50840c1899a29240f388ad1222075440b87cd034e284412c8a251eb202248908a410182068a0d3c4cd1492079c456891103aa024c69e81a387ea28f20c8c2c7139647f20bcc1e7058e0c6c16386050c4619840bc831305be096c07681250e1200744eb823d0a2600fc0c892290d1240cc2a093288323006c144822c82f31c240bc812d0b8a2f1c344932b076905e6149801b13d50576334831a826b03cc1d680f501ca0fe40678ed1039504a69d880b6824f242447e830511ed047e1268224802f181409485010c52047c14a801b002e05941154017825214ac314811f002e03b418d40178c0a0a4414a815d002e006c0088d6f03c61c3c815819b14560b8c41986ab0db6094c70380d4823f04d408f8fcd025218a429580ed0bf20b84548824d020249bc0938e072639047e0b08689025218a428080ed026a047c18b905117fa0b8445a8ada826b503c0b2903104e104ae17881650b2104a609480ed24ce40c2094c0ed0c0a18c4163940f02ca09c2076c62301da1aa4094859920ee1782094c0ed0d521874311870902521b6c3208d06825303b431185a081ff033c78e40fb849e4c42076c0ed0d1203ec11e807b1ffe09cc4a080b681f71c2481280ed228e183c312861d158e1a2431180fb1f9a3f9c8dc8de51f2200ec81c860912a503ee076861d02c21a2431184cd251203ec4a090391f22101207dc0ed02c24a243a687090c4a187487c86890c46059407f920d06de41da076c0ed02ca03ec05b40ff8cbe1f241368b4881f703fc07687090c4a503c07d81291db2409473191cd2452068c43840ff81da03cc07f4129825604a4311862518160ed2095c1291ade189432190ff0c8a062c0c891b9101207140f6412981da059207fc165016d03ee076823d00f63ffc05b40ed899a138c3308709204a1874311862501da0c4c07d90390b8a3e441b184cd04c6101207dc7090cc2426c36d40eda03604ec3c78ff50b8a183c36d8f6705e503a635486af0bba2c12000c00103e50386000875c81bf00043af40d1800206c2066c0010e51030e00087f681331bcc23b4097a072250203bc473112501d6311861d1f2240c44a083ff2136138a033c3130f1e51da02cc03d015d009e36f91c70cee2cf2002c1090559000e29585ff0a25000602c843f0006347402c80750002137c26d83a70b562f5c013814900ee14042968d3b191a025c3b2876d0f5e1cd4033877d000a1eea04bc4eb0576341203bc059074e2f5c2158d290b5601d403b80971a460f9c81a8481087634ba03bc00100b210ac69486030292137426c87c30f7e1dbc3ed8076812f025c0618d3a812f000402c842b1a52180c0a484df09b6137426c856b077600147fb87330e5e1f6c3b3807788ea194c318829909d6323202cc07718aa01dc03a807b0132000403a803d1fca0334694829905920b2c66c8ce9012e01d401e80fb0bfa10443e9878504fa0b6c07f80591965033607080748133025c03a803d032a1bac87b8d29084a34ba04bc0031a3901de04c809700ea00f403b80d1031e3f9203bc075020600f400180770042014c06640d180ea00f406881891fc9034603a80010c0638d400181cb08a2033699884371a95025e03a80ef013201d40668bc5012e0344638812b093a037c09a40d1847e36ca04bc0cd178a000c62c807509be13649e780e918e2177c11f80971896) (ReplayFast.packedGroup 6 0x3400a8207208902d605a870f0d710a2e286828b04590b4e66682d287df3d5c1d1c67302dd0e162628ffc87030d3c19242a79636014c3e7429f854e0a7a0e8c38103a10ba61fd841083fb073c0488494834b04cc0d284cd093a12cc2538a990d0e4d6c076943e834b04cc24e81fd05d20e8c25f88bd03ca0ffc554838514f205bc0d2827d87ea09f21d1c3a302660ba424e819b20a50e8e25f84a7153d066e0f181631112014c0cd427d895a2a320fec40105d904ce26184c124c212744d984a713624ee44788133134a0fd4200924d07fe26b445089a9136a0c0c25641338c4a21f208ec47102dd03f6346856c80f309dc3244059845203b4911405381de065407e80530e2e0164132831b063201e44c6405980f60162029c0fd00f606540c7803d015e014c92684f106360c6436b921f146a04ca029c05300f6063c0c482ef007a10141d68e070dd62eca07ec053031e062417783ad00f606240c7803d0dd6033c90f921b176643dc07e83ef23c20e8c0fe80ff22b20c4c38a866d01da32b2065cfb906c5014e065866b0cc619a40ca807b007a0e942b0855b25e2014c24c8800819701ec0c78189032a00f4065924d1a56072c13e811d062e0e949c2411d807a04748d2855f080909f601e807b032a032c92685f5074a09f44c640cb80f6063c0c4803d0636479408e81cb019645f22b3d24d0d4d01e60c79137027601e4375453f8e1e409229bc6a1179a20b2227c125111e038c2278509117e0d14451450986820cfc4d0444f919a23041a588a487670ecc95f43d3889e447a12bc3d304ad04e609c8c4685cb06f417244f98c8219d2158c6d509f10a9e15882a6810b15d4042441781ce295a0d7c647082d047e03f811e802f3d7400b40278bea009a01bc037035d097e2f28608837f06fc12f45038a061422296ce8514a9147e11e82708a3b03cc43c45158ac2244a27dd0550db5099e1b48266895f3e2c57c43e3895e0f8a27cc6e1173d0a6e29586e884c70bd4676416b8c0e05aa12fc1b316cd03ae07582d483a326f456f416f950605bc510846d154607441318a3104c22a9c14d8aab04be22ec049892503aa34f428a429b88da2a8c0e881e9185611b455181d11506098c5188261154e097c45d84cd02de28842c589b7153a14542d980bf05361b0c585426388da2a8c13184011175098e2368aa304c60ffc553426381ae09147fd816f83a205bc5558265154e098c12c88bb14622a0c26ed337220220320b7c46d154613344db84f903a211b455184cd136e098c45d81cf15063dc412c8a31017a036c3a18753047e13045c5816f02b22a720e8ca8309f629dc26e81d1124a075c55384f5155513ee26e81d114ee11b4551892503ae2a9c55585870e0a4b541a18a4707ea2a2c7e78fb31026205c5478387153907462368aa3080211b455184cd136e29dc0e883451442137455388bb047e2e2c54e84fb0ea21f1c81f851587ea2a2a27dc46d154613344db81d114ee0d14510823f17162a740ac832f14ce43ec24e8f71223224920e8ca7708da2a8c26689b703a213745538705168a1e7c27d88bb0a2713047fe44fb88da100455144f9822a249227ac58709db12fc26fd0d52711137623683ff1545136e127822b0d0a1b6a26cc6f92669134e85983492226176a0e9c35103a612f42c48bc30d96412a21cc439135508de4d58125046d12a6387912d223a1ae221cc1250871126e2018ad72766005c8a344198c86461c388909b0832188c7c886da86f70bb49c5423786f608220f9c1f3046e08d41188dce892f3bfc7bf8dd724161cb45e744958b0e2f22147c0e7051d124e21f8208809700e452b804b00411236484830313d9122e2bb857b0f4d07160e28a5a890f211ca104477a1523a342208f9c88eb1ae426b40038bca000a018c03109f63f7c6d5444f824a03b477244478412111c0198df0805b25e46f18df5005a392a21cc37b01c510960078015181603e2210c645050234c4989825b108e415a20ac6452089104634c842087f74b8408343f187823b9c1e143898be20a44202402b8056147c3b98fd90f561ff41c4858b1b010f6e4eb801280433fb403d8189031e31dc010886f049a1b8a1dac2d707690f4675f862e877b513466e43b58cb219cc412427fa8aa09fc1d9c2331985037e06f877f048d0e4604880931341057e11f86b5072219cc2f882e702bd0e565958885166d0e462f58198871f049492d820885674b5c092820885630acc15880f086df015c1d6435b8a423d1200fc3f5003d0cb601b8d9c806b00d40199298864b4b6c178c12501c50bbe07388268217042c97640058532001414642eda54a0ba625984bf15490b8ea27831a85bf0a449ad42898fea15041d64199956a08fc0cc82890bbe19cc15fc3ab016d0a4620085df080208fc829859a851306640af4283996e49f213ecc4325e2198c13b426d8e964a0c9494269924e248c2c38918843309c410c826e8487090c28842578a4208d417442438caa001c7ab42099cd2090c1048e471cce08cc8b4424380ca39c2106c1e30f9d082673483d907960f546ef8e6b1cde1a4c4384031806200ac01b8d8c83f709a44d541ed860e2daa0d2c927061229e2011c2f5281e008c013812b034a13e432285c0834b0bd401180ed004e04aca07820d0b8104ae39885eb0349009e01380a185ea)) (q (ReplayFast.packedGroup 6 0x9c8bd919d17164622013c17d01d20db46fb80790a5604a42fa906d02364a8c0138003074a3f3422c81bd08ae1b7c19493931d5905f6013831506d9046e013807106da03a41d5812900f20c5413c89c7029e028e5ea8df080ff271c0a78e5e804f01c41b680e9000604a42fa83a50a5641b403c854d00fe263405180e9025217d41d2852b20da01e422480271d6e3aa475e8eb908f237c2013c52b02520e9401340a38a9a14ac03c81290bea41b41d2800301d20db4038807f032a263404f8027804e3d2a04fc0791d6e10dc75d407f899a10041fa811b093e46740be81950312507403f80a317ee027c18081b682fb1334890844304f20f046fb4071875604a403c80b7085201e41d580b7047a000c1e880710bea09bc03c83ab016e08bc09482770a564bf41b680e90a9a08546b782eb07963adc75e8eb51be239b42f78bd524a60a6c42587a91d7615a4403859302fa211447e43d181d203bc1fc89190b2e37da1b6c36d00f2124c75b436d81d2000c29581290bea41b403c83d108ba43fc1b682cd1db90db603c81290a560f4400185f520da181488d80190c1e0db49b7881288bb01e4094852b08ba0f42255c64b0d4911fe0b3847f09562d5c42244ab88fe211491386cf01162ea223fcb6912da2ddc5a192ad07fa204431c41b7880211fa08dc4cd1e9501fe7dd8d65027a199a001c129000604a429585f50aca01e41bc853b25fa343408d9053036e12ac1d2807f080912ae09485f504ee14ac97e83a525d6101208dc079023511762fa845c85d717d409480790a560bac40940e9847e03a222ec6ab0d621fd435240e98bea04a489e80e9273504a62fa812884bf20e409241298cca04a403c902b036a414c32f84e3074a11720dcd317022a045c4e8417f927e4062094c1290ab61b844854129898204a411f826f00f212ac0bf80ed0f9614f411b417f898204a42618e2304de097c255853700f203cc1e5823f01ae08bc29e81b91dde3cb40bf8eb48a7b197c332807901de0fe45c792cc8a6f01e4200823f0cbe19947cf85750a6e14e607792cc8a6f293448c44ab898612ac2e0425f898209bc34686f307f2097a261c4c10cbe01e42ad84c3260d04a603c812889a7034ca0f44c38c0a16fa15fc259057d13062ad84ab049e1562255c61f0b7d129e014937d0de1127e164862c89331db40fc449594162e4c5ae933918f1022e32e882118c101e603c86690a56022c31791db088615941ff8498811701e4334852b011618c424a924d07fe206224ac0790cd214ac0458631093205762fa8276811719a43018621092a19a404540798cd214ac24f83ff0e4a127c1ff86690a56499c386815d063220649a48078893f0e94334938c893314ac4c692d100060ee4310853d0a723434a1e4495a36e0c5a23fc89912f6259491383f528d510a602d80038a56476c22180030ac910969b2876d0e6a06ec8df8efa87fb16cc1fe4035806a392a0fdce5f03f510469bf937687fb1bf42ec43cb816e08fc1fe8db916a2363c6e083d51b7e0f2c6dd8693084e36f21fecdb9016e0ff411e8d8e87fb02dc1178da7219e0a642958db712e236bc30285bf0c610d6e293835a81d70c2c07543fb8d1a415a1dec0ed1b260ef21f6c387102e3eca1e7c5b3079d0e7637c84b91fa50e0666e86bf1b2651321b5c0531b4503c630c807501e10476188811c86c3014c092434f87361a244dd40038be6000a1a1c34f093d0c96076805b19b5021e092888f041101fe03f808707e50a1e143811d00e90a1e04b811d04ca038c106cf191f521e6a08ec097003a025c1328bff08f6078c3888261084a047416e420783c608340298b1a830b030451d411da6362b047d040979246061404b8a4508de2a8408e834f06860d344da8a75143e09645408a2f249a0fd42648a8915360ec486c411d9246025c522846f1542081c08b847102de1c4c54083f50522165c0718c0b07fa386a04bc47f02de025c1038271124650349594097924604744918325050e025c4da8185040e22e40ea93af14ea4aec3f8879f0f321e543fd846f15421044389883915022a6c1fa867d28562a242149026864b0c9495a40a98152028c5654325850e061410388b927ee29d437d832514ca19fc208836105ea4e1c322915f0c2614da1b0c1850cfe4fdc53a86fb040e22e449181d50fe21e643fd86a11c6e184c0b7830d28510c969fb820706c10a1e95a8097136a0c9423f816f030a29d41988a65043a0a1c491871308ca20e454991c90c86129480d839d27490c9604b89b512464ebc08e4097812e081c1928a6506c308541374325830a248c1fd8a74830b0d8453a8aa9030a26d4491836b148a0d04192436ba56a2aa424a862512460dac120846515250dae5548185136a1254312887d153612ac17a836114ea248c5548185136a045410388b903aa0fb47298a6526da0dac83c4361955206144da8097812e4ad20c2c4cd2569025e491811d02e2081c45c809706c2287c0f481cf19ae2914540834b034a04640c287550e8a081c45c83f522222a2204bc171092a50345228923012e0e045544097892a50340b89405124629148298207117208fc540832517160cd454d8a6507c61a247298097151112560b7847f88e2248a208c1a515010fee0ab84d2840f100495a418382b202440c1919b0ea21b0c3ef847e801b) (ReplayFast.packedGroup 6 0x4da497788571429020e0bf836700c6096c35f8059080203cc0a184d1057e4dbc0e18083058a357c7f1822d0a0e083c2a3851c838710041d2828482ff03cc05b825b01de070c0318401156a0fe435f8597093a05fc0b78243231105fe1fc8597156a0164200806326fe4c9407984030a9a07342089363270e12440a7817e839b100435641c38386018a09cc0ef0d9103e62c5840880c7016409c81e701f205f4031825b1372100499289a30b6a15544d541398272079c53c805903a6269c0e641d383a6079c09c8a7901f2018c11d881b09762a1211dc2f508422c3209cc0f9097a1b4c07c913b0fda202c3f387c703ce05f4381806301e60fe45368a6b0b66161c2e888d70a9a296c10a81390759074e23680f8839b03e402c8401071a408a0e2c301167d03e60f3840114e61004552840100b226cc1a4817d264a100c839805908020e3426f406380b21004201806301f2287c5dd8a09132e0d440e681e716ea1bec5a287990eee08ec5c840f980c601640f3840105724c942018aeb14fe29cc552921909bd018e0f380f900c60164201805b03a644ec25e87e922a21ddc11d8b6280b726a41a3805b204503e602c81e708de23cc4bf897280c7288c02c89a122761fcc3d090b303ce285a02dc4b913550166201805903ce018c06381e700c601642008403012e03e402d836719c21c2431286850a2a3ec207cd2ef0b164622031c06301ca016c1b381e101f21afc26581c515fe3ebc90b82b10276338415f41c580b60d9c23b80f980c603bc02d836705961884944810b18d1018e03181e100b60a9c20080ef210a0b147f5406387f2016c17a80590802100c04b826d00c629cc053d39d150d018e201809708020b242018097103621fc0d28a7a80b70b9c02cc05908020bdc02d80f3014e27dc0f0805901f2010494481630532035c1b3826b0aba12446fb865100c506de5868331038904e61c591d080b7029c02c819f093a079c2008c9100464e2a02cc0a700b22ad402d8e1b01370fe42cb405b81ae03cc053805900b608bc0b882991daa00c476481b7013604e439e84991d8d06de6f98e188273026c39e876d036e3b0409c8da8843f509470d4139a192026a02dc05b00b2029c0f3825b08022ad41d282ed05163f24267935b09c61f8ca0084811c36293c9c5405982720e9455a821f00b23d3a10fc13903ce0be209cc3f901e6029c4fb80e503ce0784704825b08020bfc001805b0b2e123c89b8e2302721b043b884cf0436087c18682cf23321a2a186c2c50632140c8e443018d1a438a17fc0f307590be62008c91091e0e7c83f821b1f5a3e5a17bc16519210bae34a82d4859329e4535891714e629b450b81a503b216cc5e141bb9432288c0d2881b124206ec54342bf83ce0c6214dc40320e611cc134429595ee26fc876846916f90a2e271806b26b50a1689b830d131909de9c580970b0e41cc40d8a7884d7346c0388ed484cf2b14322800322bd005687a848907863e0c04081cb002a006c27d4235800e4b020fcc28517a63eba0f6cfaf050a08d41aa41bb83ae3f3a073c58709bd01661de80588097039c02541838762060a0dbc52103f106861458e890529065e0eb84de82fb100c04b4167860a2612094c1ed1c5d049e6ff8ef507b23bc208dce5f047e046c2f8900128460694a078a0f1c25046e55a8e5e820303cc72f83891cbe1c642b8823f07ee169207ec03b1abe4012078c0fd19ce158c080826b047e1c5400180f118a6414c9aa84751d45040615f80fd800603f424591c901e2046c1b38d930201046e12c80fc82030c4418783751d46065c40f84d503424fd42098b0681fb000c078830f0622158c07e83671b26163423b40fd855a068440f40f181fa0c4460583ab020203c4245822a820303f418881250192302c12c848b045a50bc9e640fd80061c54629902b024a06cc1d582cf0202156c2b080b709fe3fbc4c787f881e309cc07e40e9849e2c3a045c12501e101fe03f89c911ee0bf44e2407f80fe23f417b88f880ff0c0c17c89d8804f3b1409383070919000e03c852b025217d4836800300fe4a8c409852b025201fc2fa83a51e96046c038802701d2000c1d5906d00f215341e5835b036e00a43108299254611243098493086e0b24045842720c23bcc0be8f4881172e2c9fa8167255e4a9c133881b108a1e7c23f86cf0b5a1d5c1d083bf011641fc24a88ee836f046c14c807f0892009c07483ab025217d41d2852b20da01e41e5835b1de23cec014817da63e07da08dc52b0252139a03fc1290bea401c094898d07ea000c4b485f50a9a0a6403f81d70236053c5b8847108ca21142d98ba082370a6403f8129131a0fd4001896900e20eac2fa80790a9a0f2c1848b7108ca2e843a488ea80ff04a44c683f5000625a403885f50a9a01fc04f811b0e92262c231899c8237226c44f409f9302118c4c2407f804e03a400183ab025217d41d2852b20da01fc01484a7037629bc1178527025a091424b407f805201fc0229107084a3bfa03fcefb087e109c72d91051e0501c60948401131a01e429581290bea41b495183f9080203a400191891026165c29c4027804e05f4038836d01d20eac03c811b23d201fc04f411b823604a42fa84aa813f009c03c852b025217d4836811b25460db400191e905fe027a013c17d0a5604a41b680e91bee)))) (q (q (q (ReplayFast.packedGroup 6 0x16c189813b091d016e02d825b03ce0164200809b0b8207c4271401380b6096c0f380590192004c65392a30b820282009c0c9010601c402d80ef0026079c55a8059080203cc1fc83ad07e24f5c050912304c6376482b903d23ea2052064c2f50141029e9db82748143016c12d801303ce10042018097084609dc9c580d71036245c513935714f1025600981e700b22564041805b04b603d407280ef03ce2ad402c8401012a029c1fc91fd0b82087c39d4095956a020c03880ef0026079c02c840101e625641d68ca91c364de2041c05b04b6079c02c8083012a028418d8313284e191409a80c9037a0b8419481130a0e18d209ac05b27ae03cc04a83ac8227079c02c80a10626025409a40c980b6096c07a80e500b2072c1798323246e14342eb40a7a73e04ec3c783230395028655a809507de19cc0098401053605ba04ac05b00b2020c07a80e50dc6096c077801303ce2ad407983f9074a02546a185970192028489185c11bb215842ad81a11c36124410d814f0c21028602d825b0026079c2008403014224640ef86bb24fe450c14a409580b2079c04a83130b82026e1fc805b04b6079c200859701421cea04ac3a500b6016412d8401226e02547558c730c8a121a04ac1e700b20c6c1fc805b0106096c2018c0b0389020e75180ef002610049c0401380b60164041936700b6096c04180950cc21c2455a80f3013615d400980a70d7a1a248d640a78d560a2204dc09501da0164092808302f20bd40f384010136127408980a701c613449fa9392822706e440d925a8137025407680590e12079c55a86bd0d1203bc40a93930871020e02c81e70136448c02d81650105028655a85388107079c02c840101420e3c089881b093a020a089c059046d026e04a840100e238ea04acab5012a008c2008143012a016404d409587f2025402d81e7156a016408986bf25fe127487a82e302ca206c1c74113812a084c0f3805902262ad418d805b1aae1c24200809501de096c09c881b1db63b7c57a4113956a14e40f3840100b6059404a8ab50d7e050c24e881b16c9025602c8401012a02840f3840100b2025455a831b1aae27840dc82f0814f2ad40778b40812b016c55a805902ca0c949b3405b85b210040a3918905b2051c48c846f00b6029c55a8095093a1afa04ac2d9012a051c48c840308022e4428587970f1a01645918add067e016c38480a7156a044c8f880e516aa05349d3868706662e320a6c4cb171a045c232831f170e2d1c09d817e82270b6404a81471232100c2008b910a161e7c3ab805916462b7419f805b0e12029c55a89ab0226060476d8b8c828f029c02d8ab50d7e05340a380a70fde029c02d81e700b20c4c18d87090c8a002440f414d828e029c55a80ef1682110428841478386029c02d81e7156a016420081251816107c0728371028e053429c8edf0626253c09d83a8829b016c26583f90785051e55a80a700b60164092841f03c2205490e8b00814f02540be8147107e016c05380ed00b2049404a81e7080205320a3c1e70802016c05380ed00b2049404a8147029b06e40e980e2828f05f402d80a701da02540a385090966408a0a3c17d03ce016c05380ed00b2025455a80f3134a03b417a81250e1221ec25d8345069e05349678bc703564dd4980814682fb079c02c8401123205f42378c1482fb016c05380ed135602540f38059080240540e98438814f029c2009188814f05f40dd83f9012a10040e68197041e162c053420f880228720cbc1cd03760fe404a805b03ce016420081d303c203940cb8abd12722bb4195846b15922b9c8a38a91027647f20cbc09503ce016420084030b160cfc55b819683a7142471e41cd8376070e1fc8095156a206c2cb81388377025402d81e700b210040118d7512fa009c43d8509004e0d144ed414d9256454447b40a1824a06e4104409580b6025420081e715a606ec05080e500b2078455a814c8143100c0f3840116ea2d842c580ef0142016458c896d022e2ad41048b411d1a37ac1eb8ea107f2132c87a8f8305c506ee0f38059024a100404a8b1912da045c12880e2812b11bc48c81e700b62ad402c8401012a04940f080e5029b0534957409588de02540f3892f080625bc2c5805b156a0164200925b255e03b423b409583ce24bc201896f0b16016c55a8e8d01de37ac5a0809507ae23f492b8ea082ff0dc4071414d81da1c248f880fb0dc60dc460591b9038213ec26d90e280b70b640f38059029a26ec02d8438829b100402d81e703be24640a6840308de2d845c88aeb07f24e242d98b80829b03d4077814d00b6079c02c8401064e2c6c24e9135251905360bf805b03ce01642008b390299065e1ca8b1882ff079c02c84010b8505363c58b11068e2c9a02dc2e703ce016c17a84010806287c1fc81bb0591016e201840100b62bac06bc1e700b210042018b5914e6248455281a5032e025a02dc0d70806079c0a68ab50802183402d80ef1c7e3b841188f7480b7079c06b840109ca016c20091f703c2079c02c80e5039604ec189405b8806079c0a68ab500b226ec0778e1f012a016c4f740d785ea20fa04dc1e72245018e48c81151355016603180590c4a3d3a041c0ef0235016604180ef0136018c0bf83670d7e127468d82f500b210040a182bf06164e2c14c840101e6100c06b8df70922) (ReplayFast.packedGroup 6 0x62600988328303004c28f417f80262cca0bec0131ff105ee0098d6482f3004c7a841698026460a0b2c0131435058e009888e82a3004c7dd414f8026236a0a6c0131979051e009916281ab004c06a41438026232a09cc013119904de00988d2826b004c44a412b802622aa094c0131165049e00988ac8227004c4504109802622c2080c013118103d600988ae81e7004c46440ef8026238a072c01311a1037e00988b681af004c44840cf8026233a058c013114502be00988bc815b004c20240ab80262352051ce2f060604a2050c9490232240202bd2c303ed00464c6829100260fd413c8011220a2bcc56685972599004610488710876124c66693a10c063d04008801b099245bc056403d928207d424184d4805304642fd40239b8636a4011802900ca07ca014c0231b2200a46e583d722d100a601180a1004202bc3b687ab1b2248fc21382a51b8e37243598dce804708f405080211b52146c00980230b9601b402b80b11b8a14cc014855110061dbc9358dc2805336a40148dd105820adc07180531b6d00a614c803d0c5d008e00980b1004606540554023802602c46e580a3004636dc02980288147372c0518dcf007a07446e183d512320324239924d15d5028e16f803d8146038c01e80a10ce602ac0508dc3084e10dc6e48dcb220a48940ca8ff11c06135a050c0a1087a370a064c01304e102be28d92790e3a3642055c0e3014710fc6e140a18006374204dc5cb01360474092828680f7099404d80b70806026c41a8e6306f206cc130807b00060994050861d0c4a2bc4149904c81432ee404dc26500f601b42f885f504c2026c1ba80a1059600b416e8a3f1e6209fc051891913560454071833914ba0ffc24d40a3853217c42e58df7199e2852050c0a30e1602848418227021205a2051c5b901f609540c88168813717d42b783ff08323b3203dc26504c217c489691a9211d01b62fa836f007201b4201858e80ef105c05b406d80da06340c982ef0bea0dba036d03107fe17c435f80770c52100c0368d2d27a21a1c385883726c217d4058825d197a00742ff91b70416015c2a54077880601b40588265003a0c6a036c5f10d7e100c9b0806d04ca014c9f38017099a00749e886870e1617fc87f831905e6434ca1e406d8bea0dcc1b74059846608c47154041845a006c7f1934c805310ec07140218082008479a83670051010670e8f5f008210fc071404180423cd401ec05306290086020802101c63d7c01e83d91c3a001c1ea8f730d2610cc7b7403d9ebe008417a8f770be2010403b8e1d007a0f347b485711b0e0ed2020c02101c6052c48c403d9ee63d7c01080e31c3a05ec0cf83d71355008617a8041004200f2020c84900b23ddc0208f5f1d8e01b403d83d9051e387203dc22f00823d7c8678299053a168c789406d809600f202ccf5f0be2066421b8f7280830bd4036804080a3004c2d340418cb20e8a01ece1d00533b1c7bb82a51ebd0086763823d007a012c6e680290026153c63f80651fda00847af850f1eee063c0c48041112e3bdc8b48ec70a423cd402881f700b21d947898fd90f060b6c1008205048a0c748b940599d8e08bc29083b30096373401481f70eca3f64009822f00f600f463b8fed031e062406788971eca3bdc905824508be04b2028c3b300f63b1c117829900b200f41b58f35053a0adc7898f7918ee06fc7e6813710da3fb405580172106014420a91ba80b30ecc76380e3055208bc15a8f3505823de414c8f5f01360162050c9d7223d01660c881b500b211147b9409b8c0a420c28089d70c61008601e802080ef1bd47bb403b80ee100c41a928b007617c41fb809b259a04041e18a1b090221c204dc3ff231217dc1d583ff17e24de201dc03b0bea179c2fb847b009d01de1fb816504ca00ec1ff840300ba0eac03b809b014224645b2825d01462e6c4718afb10ed028e19d847301ae2382050c09b00760eac03b83a707ee05941ff8403106a09742a1898d1a8602841e291bb0f0e490c14f40a18be24b341e4913115b5026e01d83ab00ee08bc1ff85f10ca61c445f8825d242219cc00e8641216e01b422393791c2a028c429812680ef09942f385f7009f448c2e09057178d00ee05780a1007611ec02783ff15da2b4c380840300ba4be41fb809a809f02bc050803b0806013c03b88c6809f0fdc05780a1009e00ec1ff80c925462ba2064c0af014200ec23d805d125a032406f81dd222e20c206fc92f08e62b52064cae508e624ca057c403019220d402792a308f6028440985f107ee00ec1ff80df015e165c35640df8072043206bc887170103260a880a1807611ec1ff85f10e2204ac2b183f717e20074766927109ca4de41a385971c35013e51f803b8076100c910825d106a0b3485b916d0a0e0a04116403b8806398c41a825d0142286c01d806d20fe0b3c02780c902a2158c33940c987ee07c40d78c57052e25dc2cb86c481430b5c16686050006100c731816507fe17c4050871117e200742dd920920ae0b4c0cf83a710a2418c8fa40a181424a8c0a840a185ae0b343028403106a398c23d83ff0be2204c14b821d07ee0f1411e86ac8123460c048409b95a623144438ae2812b11c448c40919162408c45b408381224442038c35f01bd016e009826e80b3004c56d80b08027004c07a80e5012a058c0e581e700b2)) (q (ReplayFast.packedGroup 6 0x994818807b230200742f885cb1c36083408e935a80cf019c04ec91908de02c2033c5f500ce0ffc818831b0e2216f404e83131d0a00a48c0801d0be2205427193c51fe9019e818831306361914388806707fe179c80b88df198200748c085f1102a028a033c067206102c61ff8a7e81470ffc9bc409da88a0c6a039c1091036037a02cc493005d01364a180ea803b0ffc00e935a809716dc86390bd048d011e02c8df4801f003c5d7403b814638bc0b389668067032410a805a805f00bc1d580aa805f02ac039802f1c1e00e40658eb71e86012c2a282091e7600cc91c8ef1008e10bc122836300760a3a017c073015600bc026824b0a0a47fa017c02f00ca3f0c7a28f3d0ad601cc0658eb710ca3bc438e825702562f2c3b281cf0b963f643d78363076e09149058d20805f3adc055807313e6383c01780cb10ca3d0c60f8f311de2091429a8435008e0e9c79d4073815601cc0b8828f1c1e02740588208813b02ac03981711d6e2194065828f1c1e4884778871d0eca1c849f283a71e7e335479d407380e608f47074073815602240678f4102363cb40328f450d363adc01780cb10ca3d0c38e81870eda1dac3b4873d0f26201c04e859300e6173c8ad835706a60aec15782a3063a08246b78f0a819f033c03280cb1d6e21947a180e1074e165c3958f3b07c23cfc299844b06fa46d43db40e181124b340b289aa819f3d0c0328f45019e1f0c3db82091d6e032c1d38f3b01c20f8401780890b2e3cb479e92cd19720d92070cf430a6608241be83b70892112c79e8f3f09024e8481e8f470ce60b448ba40cf84123adc3b783651e59032e0328eb71e8a08cc79640b182ee3cb2055cdb9015601946e040ab815610dc6df40ab8156363c1528da68157153c2498db880ff1c1443a4061805219ca027c0bf0b0500b60148065070100a6027802d0c4a0194681924d020203b438486bd2136138407080290219013e080802d009e426c3058018809f066c085802d805a18940768125019500de181881a805b18940168037009e11bc521404f805a18944884037805a1874311804f1f223eac31280ed098e00dc47b813512a2252448c81b3129900de311861d009e3eac263938f005a189407681250b8a1274232806101e22bc482981e9031e269408a807f026e039407980ab019e4b9c01b407f948228f41f18a3a80c31194016861d0c46013c7c88fab0c4a03b4030810f0162274c4e689ab00fe12b2087c46500c21874311804f1f2200b431284c70dce03b408a832f068a04c409c810f026e050c08c81988273188c30e8fab0dce18945948b0902322aea098c4c7009e1b9c30e86230c4a03b459093931572046680d821d26e1043e04183e30e822cc459a87c712c6406a030c4c7005a188c30e804f1f561894076925b162e018458989c907c604e2030c04f0dce187431280ed27262d7c0d3845b158e3e8a016c02d0c3a188c030804e80ff0bd4133807e80c33e44087402d8c3a188c0278f911f5602b4016804f01e22bc430e86230b8a1894373863301da3eac38481e9098e00540c789ab024a01844788075006e11944d7402d8c3a1894311804f0dce03c43198af101da04947c885c51f561c241a58119066a04c40f484c7002a065c0c7803702b2187431186250dce03c431986b50ca615dc1ed9371055200b429890e903623944726844b14f9063e149928f032a2c520acc14d051e254a01bc6e70d6a00dc0ac8b4114b9056688693d51c6104c6027861d0c463e447d580ac821b2584230846f12b9013e3558941009e414c3848be70db50386a36846108de240a027c6ab0e121b6c321804f0c4618945e381af01c2250435a80ed021a01fc4a58131068a4b3c495413188ca2512086cbf9021a0aca027c0e10d561c2436d86430c4a03b4340804f08c22782027c6250d561c2436d864302021bcc4a084c72742013c43841018c4a03b409240e18c461aac38486db0c8603b4070850906560d040d789df08ca06aa070c6ab0e121b6c3218941178e188c31280ed01c206bc4f4838f00fe0cd4232895a81c3188c35587090db641dc3218941178e1894076839b0afa088c9f980e1069601fc1c740e193422ac444e8101031e2b0c5678ad1017a04c40ac80e100e21f8484841b3a102020a0d7c6db043a41da0d5c32b068223ea041c1cf010502d603280b48347171c26941a1836a0b920cfc23d0585057e1b3815e8267019429f406182662772005c0610015053e39f819515b1021e0a78086833717c411f80c88223136c112410f8b8a016a085c7090d79032e03a80e280db4ddc0fd4049809213341478049099a00dc31083671716106c0a6870d059601e41d694150a821aac00c40498c4a263401bc03700fa10c4310862900f201b411e80c906c61c3c0f185c500920444069818d0d5611541d6404980da067a01bc43100fa0b1c31082cb06e600e42828525006e042c0c440378072043c94f804915b608a201ac32d006e00d203ec23d00da2fe4266819b099601f481080ad072e032a0cdc1a102230d9c9b08bf900a6213c0888bf900da03241bb819b191106860368bf9033f1334056407d81da447a037c07d0d1e46ec8164013802601ba048c0130121021e00980868333004c227419780260ba20cac01325c1064e00982188323004c0d140178026005a0c7c0130a51) (ReplayFast.packedGroup 6 0x26ac7c390851db24fb4710806b0dde207c772862b0d21005648c8a85068628ea003c30f002a03c49268039075a0c441b0803507ea0d9c17a86530012007c037802718d23b3c0038101018e039404b822f04b217342c390e910a62964519863d025e0922013c31100120fd4926801506c203c401c83ad003e3b940f4871b004e3e1c8e6810d04b20542013c66117f200f412c81ee803f07a438d9441094a4b6440f80ff090a2b8200ad24d062200540bf801e802b49341fa81e90e36009c00a8481103e1a3c282801e804f0d9c5a08e1b004e0aec6fb4027812e0d9c6fb83671c362d041fa830f0622030400480290292009a014c135129223dc4aa81cf02ee013a013c009028a05040138163017e20c43a08747102e404c58189d506ba05cc0664027857604544e6401f87ea07a438d84f101e20c3c18883670ca600240138cad0cc2007c8dc8c0b024a3f3410889891f0e124411a8e1b1bee45ec04b80c1054635f46fe8427038e162c71c401f804e198418883f506ce00246568ee503d21c6c278801f049e033a00fc01f0245009e1fa81e90e3603c418783112882129496c864d0c7e009c40f83ad024240dc0a7402783d21c6c27891b9181604940c58809049a035200dc0c718d1006660591b904b21c6c26481e507ea043406a89e506aa2bfc51d82bd0546015417080ec802707a438d80192242455c0c5805107ea004c078944101fe0eb2009c0510146004c90b906102060fac0708253075a114457f4019824a3f8c05181e90e360024278824d04e61354894822b0af61b6c009848502d5004e0f68a18801313343868019093a131c00480270052006c708803b005a1ae43428683002601040178a1880270024014801b0e1a006402484c70026153c0fc401b8012046400d40498052002400c84c70e1a13340e08fe3142500ee0148e52803700a400480191c22133400d870d098e004c82980fd0a9e00ec72989e503f24e4a01dc6ab05120182014c15f0031009e0328009004e04641178de6804f0024117870d099a394c0e08fe30221004e830917b0d061ae2008d2330086353a004c0090022004c013801900920d9c0588029098e473427781070e1a09341fa810c80532d0401d8c68804f004c0148d36802713dc004401180120b5c013802920a600444098029004e0044009800920a60164166406181ee0ee202cc0090502133400c86b5005202c426393a100c60fd424e8c69007602240a5843f085625a404f8f81076224144af9235132500ee559884c804f004c00490530032131c2668063004e4ff40148812804f02c435a92cd0cae029443840138032002482982090052131c166860f10263fd454a400980ea00ec004802900fa038a004c01300ea00ec104801900ca1c3440f8671001201645a0802680b3006403284c7099a195c8298e53083a20bc17d4013807601d400c801300ca131c277870d099a1b7c3738099103e2b8425b83eb0482020432b8b4100b100ee00c8013098e1c3403c881f00761b9c8c28ae080770064263801300f2019438686b90d060e9436c4027a0a63092009c019098e127426683f500da0184829808700fa10e407180b524b6004c03d8027030600ea03ec4cd20a6021c1fa8019098e01f452380b504123094013803b06820f8c5b9407d899a414c04383f50032131c03a8209184a009c01d83e300f628e4183896a80f70c14184894c80eb133403a40138216004c05584ad02920282036c06d123213344d5802d00f601fc2a48a3a80f70064263831b062e096446f827880db00b403284cd003601b40a6828f00f6101c03e941480db019403a8b4080370064058809b0382007a00cc0ef00ca1c3435e90fb171601b487e801b106e0062077c0ef00ca1afc08cc2cb1c2103be829805b00db159c036823f171501b6036823f0acd01b638690fb01de414c2b3802d099a157411e881500da4e4c9bb859f085901b640a806c81df159c12c870d06ce1afc87f802d04960c6c16384f1111a0c6205ad25d148d01fe48c847115bd01662668118808324644d5811514d64e4c23880b501de2d6c03f402fa7ee414c02082590631004e02e802f00b210f421b801300a23d4a009c05d0026016208ccaaf046d021604e81190162021208cc02d02661c3c266806503821ae4039868307ce50f2042c06521fe4d84099870f03c63224042819c821f08bc04e4033845e028a00ec01d0065025e00e8096821b00740cb410b803a5012080c01d04d103de00e819281e700740c840c7803a031a076c01d138503ae00e907281cb00740be40e1803a2f42067c01d0b91032e00e8b2c8193007459d40b5803a2e5a058c0ad098e1572056c02926b5016e00e805a814700741b1409d803a032204dc01d07d23e0c26380ac80f70d9c35f836725fe01ec04d870d099a2e2c32b83eb103d026e1b3852f013600e601c828f031a062204dc01d075a01cc1cc80b5030101ee2a7805306ce4a0435f4073803a02b2033c02901ed00761ff901d0bea00749e584e2803b40742f3801d04ba40c403385f50c4e25042bd84e3274a3c040d08b6e803b01ec2f885f500ce40c480e8311025a091496e8653013a0bd400e85cb03e609fc27981a5147e1ff40398fd9012648cc5e0407ba03a019c818831105ea332404e406780ce0ffc03d90310136462203dc3ff00ce))) (q (q (ReplayFast.packedGroup 6 0x46c48a086f7101e23c43fd8f8727fe247a015c02f005500f60ee81d901ad00ee02d803b145a001c0b78471121d00ee237890e802f00949548a4f036e4cec5864005802e0014896901705d6004a01cca2304b228ca015c5b31fb900960128471122d0096084891703aa025c53581a5005629cc0128a790b0e305c05385170aaa16c42d7885910b6185427e402b812e009453c8109003a296c53581fd135206940b7871310720fd45388a6d02b603148094025805a05ba011c025202500860328021004600ac70f40358b12037c0208a7e8057019400c8104804f00ac919401f802a2ff200dc0471c310066117824b0145005e00b837706ea00140268012802b00540b08bf8802b005405b801903c60bba00cc077002b2fe400a801300a6081c0f18019062e006c56d89cb02760ab401c898c803709340514015814609341038adb00a600540328151003e4fd416a91cd0035007e0a8830b02f604f41bb80a301d20b1c229881e8033001c38a8b4b061e0c4400c81e3040e028c0cf824d095e3faa00ccb4b06220dac009830f0e2a001c05980a306ea067c078824d005a12bc29693f50c2600640018549041a12c44dc89b30226429404b40199342006449c8937094624f200cc3431445005e14682d700250056344870f00ca1ae45fc8017228d000e48c809701ae00540138035000600ec01e801911fa25b4020800912e5006600a8003007600f401a80d7004e00644cc8907003e010637b84c506a20e1440b882b2141006600a8003007600f401a802717f2035c1c88009000e2ef448490df003100f649c892f000e24ea001c035000500ee1b4809c806b00542c3858b1272002449e4003802a2484004892700122ef432980d7004e0e445fc84bf0c2e38fc72184d50c5e000c720865b1c2e0b1c70f93f51d35009e04e8027006a00244934039801218ba01ac0151241009e00a80271f0e2482013c90d006a247c013891a806b00541fa8920804f1bdc2c583ec804b0e1c40b401f805a266a00cc99f0012266200ac0d7002a024c4864015814613a403980250b1600541cb8fb9075e035c00c84b3211900663f487c509660f7200ac91d004a162c00a80d703ba00643ec87d50e8a202c3f380d90baa42348a6870700ba153424e87a3003d006606b80250966006200fc4e900ca068c233801f0e9e49c200fc99500ce264a00cc58b221e0774381908d01f23f54a0594170fd206b405c80bb1fc21b3c2d885af0eee1f1400f83df07ba146400c83af03921132012c0d703ba2104012893d1262161c26c8f590fd61fa449487d70f8a0f7c1ee83af004e0f847dc838b072e24d41ce80a70aaa06b405c80bb0a461b3c2d885af089a345c7f08018804f035c0ee8025127a13643f6880b0b0e1c0c7d98932804b005406b84e900e6009c0428937094247744948fb9005a0e5c950893a802b13a400a85870b1624f401692ee802b13a406b839100e6210c00a89a1125212ec44587e90f8a0f741d78fb9072e3b3200ac0d7004a12ec817834b0029009627480730966035c42188f5107a0f840ee8703211a03e47ea941728161fac3f486cf0b6216bc0d680b901763f843eb87c507be0f7428c83af00323ee41c58397089a240a009d4570012292401a9457004a28e400380090c5e004c5234035a8ae00940c28a38804b00d404b8705024e00941b49457001225649d140358f3e1d1c093802528ae002401a89d5164e020c1fa8b2e806b515c3ce880b012e009401c89ab202600d201cc097024e434451d403587ea2732012d45707ea515c004802512aa00ec5974025806a049c0ed8025019613d458f40258072291c37d803502e2049c0ed80bf012e16cc4408d27274616242c3879f0f3a1d1c3e6880b106242bc92783fd004a01142ab919f0a661ce439091c4807300d4a2b915d093a00f404b8653024e076c1b484df0072161c6ec403d824e076c06580e7163d00d651e9457001200d44aa803b964e515c00480c9024e0aac2568a4705ea0bf41338b02806b0da404e8331146e515c0f280350ca61c4c01d82f50072025a01dc21d07f6085440e84f9019e2f1c6268195095d00e60938883095a489c4338869005e246201ac127148e025c01a84ad012900d60938a4728ae076c1b49309184a185c027869d011244844a6402f817e16cc38281db06b21e7c3cb879d0e8e1f34405883107ca3ecc02f85330b0a160427e85530cf61ff406187210c760e4a014d1032091009e042874e802b1c0c8469417182e024c7ea87e70fd21b2c2d985b10b5e502c3ef87770f8a06a405c80bb1fc20f741ef8519003e006423e83bb002a1f0a00cc37f00320eec89787c1081e1d8200fc1eb04710066206840b201900563b784eb0471004e32986970115001e829924d000e0c3c188871b00120fd400a801f04be04940788027005200bc00f8311024a0d8400383670032004a017cc0b07a60a8431580fa8053062c0788311093a0ca433c83ad071600bc12c8a1900522a1404b83cf14f500be0948a2914f602f40254029950a0d3451d40279f9a4b64560401f87ea001c18783110012007c26a8439066e4fd42cb8068803f03c4a01801507ea0c441b381e90e3600241d6801f1dca009c1508bfd047a22d425b801a804f07bc12982590036180c3764015800e0c440f48009007214140bf83a7002a) (ReplayFast.packedGroup 5 0x176a005c0bd000e21844318003028e025c0a9815502ae298c00787810ef21d1c40680db01ba45ac046817500be002c38f87ad0eca494c8798ec0803309640064011812e0044881913a802f137401d4007801a001c00b400d8006025c01281d7001a005c00c80290036009c851879d1016194c04b885d10be0fd40158a7a803700a400d800d002e1c4c0128009012e0cc441c83f5003a50c4530802314bd00a600b800d003200940048a8500520bd41338b0c805309f404b401b8032000c01281d70012025c00d90a30f3e00a44dc8513150900a608780250006075c00d8027143226ac04b90a30f3e1d5c02d8029022a0e0c10a8a5c8053009400181d70036009c0048e60804f13d404b401b80b600244d3821505050066087812b001202bc001802503ae025c02d801921461e643fd821501ea1a8c09440198012016c087812b042a05a200bc16f08e2000a006c0250012006c0098027001a462400c8a4f002e50c41769022802f4b7c9bc400d804e000c01281d7012e00240d290490fce1de4811809d001a269c0bc800f842a413c01d400d800600940eb8027034a002401683090036025c00780290076004c17a816f042a005c322800d0152092c10b875b20fe3b62007c009034a043c048800f025500b604b81a520921fcc3d0935f0049009e001802503ae043c004809701d629fc5528a1d034a016c26f82151f2d006e001802503ae002404b8299060600640d2801b01d62a945ac84de803700dc012401986f6002600480408023096401d4003802200bc12c80028023004400c802d1ef6043c007890c802300449ad4019802201040088921004a408c25a89268023000c0088259005d00460018009004a00440078f7a8023035c0ed8927012e04042768918801f085402d400580e6043c0478047012e003c0028065039e004400d8c6504fe00642f1803a803307cc00c8bc1008608bc1228203018e3f6470f8dfb0eca0d2c02b401b845e03c41d2803301a6171c7dc8221016e057407083c706ea0ddc0b681ff202e4fd40e58957007e43ba008c047012e08bc00883a501e50046007808f003208bc0328bc103e609fc08f80fb16020fcc018801b072e00cc0028065048a009c0088035007a11a454b400f801e025a023c22f02e22fe2007c00f000a00d601a8aa4808b05c41c6400f80ba023c0028171012e0e3468b4005821e02b41178065000a14142544005815a01941178171016e0dd438792ff038244b411784a9023e003c002403d811e437a017c02f007a0106016935a807b025c0178921007a00ec2da89270aaa2462017c91901ae001c004803b012e0404493816f0b6a)) (q (ReplayFast.packedGroup 3 0x37c12c801714fd0006003935b000e002c50e80970012410400089b3000a1bdc0068003275e03c40098af1069a186c08b8a5324f6003c53186ff24b21e2434f400f814609140f18161002a007c0ce81650041002e2378002800b000c004800708de2a92000c0090002001c0578005012e2a940068a8510d600e2000c003000e000423780de8003001c0018005000211bc50e4001812e1bdc0018007001a002400880190076011400580bd028e025c0078a630dfe0cf400081150b29000619e80bd06be1bdc00d87910642000200dc75701a204fc1c1400f817a025c2da8171028e003c0388781025e1d5c529827b2822) (ReplayFast.packedGroup 0 0x1846f0002025c0028007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27169 : (runProg 6 (evenMask 217) (s27169,get4 s27169 0) p27169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h84 h85 h88 h94 h98 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u21 := (R u85 Z1023 85)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have good : Claims4 f s27169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),Z5170,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6035 u82 82),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2943 113),(R Z6921 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4692,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,(R (R (R Z5282 u20 20) u84 84) u102 102),Z1262,Z1262⟩,⟨Z2326,(R Z6186 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z7126 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4913 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5519,Z1404,Z1404⟩,⟨(R u113 Z2526 113),Z6492,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z7361 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z694,(R Z5030 u76 76),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5792 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2755,Z6700,Z2755,Z2755⟩,⟨Z3542,(R Z7742 u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3864,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u85 Z1063 85),(R (R Z5206 u20 20) u84 84),(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨(R Z2134 u106 106),Z6070,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2998,(R Z6991 u94 94),Z2998,Z2998⟩⟩,⟨⟨Z275,(R (R Z4751 u20 20) u84 84),Z275,Z275⟩,⟨Z1292,(R (R Z5307 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2350,(R Z6228 u82 82),Z2350,Z2350⟩,⟨Z3200,Z7168,Z3200,Z3200⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4933 u20 20) u76 76) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1471 u21 21),(R Z5553 u102 102),(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨(R u49 Z2548 49),(R Z6538 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R Z7595 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5057 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1809,Z5826,Z1809,Z1809⟩,⟨(R Z2800 u102 102),(R Z6738 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3619,Z7806,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,(R Z4057 u76 76),Z88,Z88⟩,⟨(R u85 Z1112 85),(R (R Z5230 u20 20) u84 84),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z6103 u82 82),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u127 Z3049 127),Z7034,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4788,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,Z5339,Z1308,Z1308⟩,⟨(R u42 Z2366 42),Z6272,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R Z3229 u94 94),(R (R (R Z7238 u82 82) u94 94) u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4966 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1512,(R Z5599 u102 102),Z1512,Z1512⟩,⟨(R u113 Z2632 113),(R Z6567 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z7648 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),Z5084,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1918 u102 102),Z5956,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z6827,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3668⟩⟩,⟨⟨⟨Z152,(R (R Z4237 u20 20) u84 84),Z152,Z152⟩,⟨(R u88 Z1217 88),(R (R Z5253 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6146,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3101,(R Z7096 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u88 Z382 88),(R Z4872 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R Z5389 u102 102),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6448,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7288 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4998 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5721 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2687 100),Z6627,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3465,(R (R Z7695 u94 94) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),Z5134,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,Z6000,Z1977,Z1977⟩,⟨(R u88 Z2889 88),(R Z6890 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,Z5187,Z961,Z961⟩,⟨(R u42 Z2084 42),Z6050,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2953 113),(R Z6961 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z4716,Z247,Z247⟩,⟨Z1273,(R (R Z5289 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2330,(R (R Z6192 u82 82) u94 94),Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R Z7133 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4919 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z5524,Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R Z6500 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z7567 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z702,(R Z5043 u76 76),Z702,Z702⟩,⟨(R Z1735 u36 36),(R Z5804 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2768,Z6710,Z2768,Z2768⟩,⟨Z3570,(R Z7747 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1072 u81 81) 85),(R (R (R Z5213 u20 20) u84 84) u102 102),(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6079,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z3009,(R Z6998 u98 98),Z3009,Z3009⟩⟩,⟨⟨Z290,Z4764,Z290,Z290⟩,⟨Z1296,(R (R Z5311 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u42 Z2354 42),Z6242,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3208,(R Z7176 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z510 u106 106),(R Z4937 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1496 u94 94),Z5560,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2568 113),(R Z6547 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,Z7631,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5062 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1854 100),Z5833,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2804 u102 102),(R (R Z6753 u82 82) u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3635,Z7815,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4100 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R (R Z5234 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4799,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1324,Z5359,Z1324,Z1324⟩,⟨Z2378,Z6282,Z2378,Z2378⟩,⟨(R u63 Z3237 63),(R (R Z7246 u82 82) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4971 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1516,(R Z5623 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z7654,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),Z5104,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1929,(R Z5962 u82 82),Z1929,Z1929⟩,⟨Z2855,(R Z6833 u94 94),Z2855,Z2855⟩,Z3682⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4387 u102 102),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5257 u20 20) u84 84),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u44 Z2249 44),Z6156,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3112,(R Z7108 u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u104 Z392 104),Z4890,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1383,Z5406,Z1383,Z1383⟩,⟨Z2454,(R Z6455 u98 98),Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R Z7322 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5006 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z5728,Z1606,Z1606⟩,⟨(R u49 Z2701 49),Z6660,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3491,(R Z7709 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z794 79),Z5142,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2006 104),Z6014,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2897 104),Z6897,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5194 u20 20) u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2109,(R Z6058 u94 94),Z2109,Z2109⟩,⟨Z2961,Z6974,Z2961,Z2961⟩⟩,⟨⟨Z262,(R (R (R Z4734 u20 20) u76 76) u84 84),Z262,Z262⟩,⟨(R Z1283 u81 81),(R (R Z5299 u20 20) u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2341,(R Z6200 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3165 127),Z7144,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,(R (R (R Z4923 u20 20) u76 76) u84 84),Z459,Z459⟩,⟨Z1433,(R Z5533 u102 102),Z1433,Z1433⟩,⟨(R u113 Z2537 113),(R Z6522 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R Z7580 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z710,(R Z5047 u76 76),Z710,Z710⟩,⟨(R Z1788 u36 36),(R Z5811 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2776,(R Z6720 u94 94),Z2776,Z2776⟩,⟨Z3595,(R Z7758 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R (R Z5220 u20 20) u84 84),Z1093,Z1093⟩,⟨(R u42 Z2144 42),Z6090,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3015 u106 106),Z7012,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4773 u20 20) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1300,Z5316,Z1300,Z1300⟩,⟨Z2358,(R Z6254 u98 98),Z2358,Z2358⟩,⟨Z3215,(R Z7224 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4943 u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z5572,Z1504,Z1504⟩,⟨Z2594,(R Z6556 u98 98),Z2594,Z2594⟩,⟨Z3353,(R Z7637 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5068 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,Z5859,Z1873,Z1873⟩,⟨(R u63 Z2811 63),(R Z6808 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3644,Z7849,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4116 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z5241 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2230,(R Z6128 u94 94),Z2230,Z2230⟩,⟨Z3068,(R Z7047 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),Z4818,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1337 u94 94),Z5368,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6402,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3244 63),(R (R Z7253 u82 82) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z586,(R Z4976 u76 76),Z586,Z586⟩,⟨Z1520,Z5659,Z1520,Z1520⟩,⟨(R (R Z2670 u20 20) u36 36),Z6607,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3451,Z7683,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),Z5111,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1933,Z5984,Z1933,Z1933⟩,⟨(R Z2880 u40 40),(R Z6838 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3699⟩⟩,⟨⟨⟨Z194,Z4628,Z194,Z194⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5263 u20 20) u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6163,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R Z3120 u108 108),Z7116,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1392,Z5415,Z1392,Z1392⟩,⟨(R Z2503 u108 108),Z6471,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3262 127),(R Z7333 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z671,(R Z5010 u76 76),Z671,Z671⟩,⟨(R Z1630 u24 24),Z5741,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2732 113),Z6667,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7722 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R Z885 u20 20),(R Z5157 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z2013 104),Z6024,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6905 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1053 85),(R (R (R Z5199 u20 20) u84 84) u102 102),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z2128,(R Z6063 u98 98),Z2128,Z2128⟩,⟨(R u42 Z2981 42),(R (R Z6982 u94 94) u98 98),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z270,(R (R Z4742 u76 76) u102 102),Z270,Z270⟩,⟨Z1288,(R (R Z5303 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2345,(R Z6219 u82 82),Z2345,Z2345⟩,⟨Z3195,Z7151,Z3195,Z3195⟩⟩,⟨⟨(R u42 Z478 42),(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5538,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2544 49),(R Z6531 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R Z7589 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z719,(R Z5052 u76 76),Z719,Z719⟩,⟨(R u100 Z1797 100),(R Z5815 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2781,Z6729,Z2781,Z2781⟩,⟨Z3615,(R Z7766 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1099 u21 21) u24 24),(R (R Z5224 u20 20) u84 84),(R (R Z1099 u21 21) u24 24),(R (R Z1099 u21 21) u24 24)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6096,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u63 Z3025 63),Z7025,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4781 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1304,(R Z5331 u102 102),Z1304,Z1304⟩,⟨Z2362,Z6262,Z2362,Z2362⟩,⟨(R Z3225 u94 94),(R Z7229 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4948 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,Z5583,Z1508,Z1508⟩,⟨(R u113 Z2621 113),(R Z6562 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,(R Z7642 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5072 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,Z5869,Z1896,Z1896⟩,⟨(R u127 Z2834 127),(R Z6819 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4209 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1210 88),(R (R Z5246 u20 20) u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2237 u108 108),Z6135,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),(R Z7057 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4855,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,(R Z5382 u102 102),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6411 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7268 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4989 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5694,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2678,Z6618,Z2678,Z2678⟩,⟨Z3458,(R (R Z7689 u94 94) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),Z5116,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1943,(R Z5992 u98 98),Z1943,Z1943⟩,⟨(R (R Z2884 u24 24) u40 40),Z6861,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1248,(R (R Z5267 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2300,(R Z6170 u82 82),Z2300,Z2300⟩,⟨Z3124,(R Z7120 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),(R Z4908 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1397,(R Z5477 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2515 49),Z6486,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R Z7351 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,(R (R Z5025 u76 76) u102 102),Z689,Z689⟩,⟨(R Z1655 u94 94),Z5749,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2743 113),Z6694,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R Z7731 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z889,Z5166,Z889,Z889⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6030,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2912,(R Z6914 u82 82),Z2912,Z2912⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z5171,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6036 u82 82),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2946 113),(R Z6922 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z4700,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1264,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1264,Z1264⟩,⟨Z2327,(R Z6188 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R Z7127 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4915 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z5520,Z1406,Z1406⟩,⟨(R u113 Z2527 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7364,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,(R Z5032 u76 76),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5794 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2756,Z6702,Z2756,Z2756⟩,⟨Z3553,(R Z7744 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u85 Z1064 85),(R (R Z5207 u20 20) u84 84),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z2135,Z6071,Z2135,Z2135⟩,⟨Z3002,(R Z6993 u98 98),Z3002,Z3002⟩⟩,⟨⟨Z281,Z4754,Z281,Z281⟩,⟨Z1293,(R (R Z5308 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2351,(R Z6230 u82 82),Z2351,Z2351⟩,⟨Z3201,Z7169,Z3201,Z3201⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4934 u20 20) u76 76) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u85 Z1490 85),(R Z5555 u102 102),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u49 Z2549 49),(R Z6539 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z7596 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5058 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,Z5828,Z1817,Z1817⟩,⟨Z2801,Z6746,Z2801,Z2801⟩,⟨Z3620,Z7807,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4072 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1118 88),(R (R Z5231 u20 20) u84 84),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u42 Z2153 42),(R Z6104 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3050 127),Z7036,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4790 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1311,Z5341,Z1311,Z1311⟩,⟨(R u42 Z2367 42),Z6278,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3232 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z576,(R Z4967 u76 76),Z576,Z576⟩,⟨Z1513,Z5604,Z1513,Z1513⟩,⟨(R u113 Z2633 113),(R Z6568 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R Z7649 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),Z5087,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1919 u102 102),Z5958,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z6829 u94 94) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3670⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4239 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1222 88),(R (R Z5254 u20 20) u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6147,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3106,Z7104,Z3106,Z3106⟩⟩,⟨⟨(R u88 Z385 88),(R Z4874 u102 102),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1371,Z5393,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6450 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7290 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5001 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5722 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2690 100),Z6628,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3467,(R (R Z7696 u94 94) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z787 79),Z5137,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2001 u40 40),Z6006,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2891 104),(R Z6891 u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5188,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u42 Z2089 42),Z6052,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2955 113),Z6970,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z249,Z4724,Z249,Z249⟩,⟨Z1274,(R (R Z5290 u20 20) u84 84),Z1274,Z1274⟩,⟨Z2338,(R (R Z6194 u82 82) u98 98),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z7134 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4920 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1421,Z5526,Z1421,Z1421⟩,⟨(R u113 Z2532 113),(R Z6503 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7568 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z704,(R Z5044 u76 76),Z704,Z704⟩,⟨Z1765,(R Z5805 u102 102),Z1765,Z1765⟩,⟨Z2769,Z6711,Z2769,Z2769⟩,⟨Z3575,(R Z7755 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1074 u81 81) 85),(R (R Z5214 u20 20) u84 84),(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6080,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R Z3012 u106 106),(R Z6999 u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z294,(R (R Z4768 u20 20) u84 84),Z294,Z294⟩,⟨Z1297,(R (R Z5312 u20 20) u84 84),Z1297,Z1297⟩,⟨(R u42 Z2355 42),Z6246,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3209,(R Z7215 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4938 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1501,Z5562,Z1501,Z1501⟩,⟨(R u113 Z2569 113),(R Z6548 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,Z7632,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5853,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2805 u102 102),(R (R Z6754 u82 82) u98 98),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3639,Z7817,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4104 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u85 Z1156 85) 88),(R (R Z5235 u20 20) u84 84),(R u88 (R u85 Z1156 85) 88),(R u88 (R u85 Z1156 85) 88)⟩,⟨(R u44 Z2191 44),Z6123,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),(R (R Z7043 u82 82) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4814,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1330,Z5362,Z1330,Z1330⟩,⟨Z2384,Z6286,Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4973 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1517,(R Z5654 u102 102),Z1517,Z1517⟩,⟨Z2645,Z6587,Z2645,Z2645⟩,⟨Z3417,Z7663,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z757 79),(R Z5106 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1930,(R Z5964 u82 82),Z1930,Z1930⟩,⟨Z2859,(R Z6835 u94 94),Z2859,Z2859⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4464,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R (R Z5259 u20 20) u84 84) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 Z2252 44),Z6158,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3115,Z7110,Z3115,Z3115⟩⟩,⟨⟨(R u88 Z393 88),Z4892,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1388,Z5412,Z1388,Z1388⟩,⟨(R Z2478 u40 40),(R Z6456 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),Z7330,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5007 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),Z5730,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),Z6662,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R Z7710 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5144,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2007 104),Z6015,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2898 88),Z6899,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u81 81),(R (R Z5195 u20 20) u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2121,(R Z6059 u94 94),Z2121,Z2121⟩,⟨Z2965,Z6978,Z2965,Z2965⟩⟩,⟨⟨Z263,(R Z4735 u76 76),Z263,Z263⟩,⟨(R Z1285 u81 81),(R (R Z5300 u20 20) u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2342,(R Z6202 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z7146,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,(R (R (R Z4924 u20 20) u76 76) u84 84),Z471,Z471⟩,⟨(R (R Z1441 u76 76) u84 84),Z5534,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6526 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3296 127),(R Z7585 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z712,(R Z5049 u76 76),Z712,Z712⟩,⟨(R Z1789 u36 36),(R Z5812 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2777,(R Z6721 u98 98),Z2777,Z2777⟩,⟨Z3602,(R Z7763 u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1094,(R (R Z5221 u20 20) u84 84),Z1094,Z1094⟩,⟨(R u42 Z2145 42),Z6091,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3016 u106 106),Z7013,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4775 u20 20) u84 84) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1301,Z5327,Z1301,Z1301⟩,⟨(R u42 Z2359 42),(R Z6255 u98 98),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3217,(R Z7226 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z550 79),(R Z4944 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1505,Z5573,Z1505,Z1505⟩,⟨(R u49 Z2597 49),(R Z6558 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,(R Z7639 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5069 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,Z5860,Z1892,Z1892⟩,⟨(R u63 Z2814 63),Z6816,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3645,Z7852,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1165 88),(R (R Z5243 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2231,(R Z6130 u98 98),Z2231,Z2231⟩,⟨Z3071,(R Z7050 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),Z4820,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1338 u82 82),Z5369,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2398 u102 102),Z6404,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3247 63),(R (R Z7254 u82 82) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4977 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1524,Z5662,Z1524,Z1524⟩,⟨(R (R Z2671 u20 20) u36 36),Z6608,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3452,Z7684,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),Z5112,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1934,(R Z5986 u94 94),Z1934,Z1934⟩,⟨(R Z2881 u24 24),(R Z6840 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4640,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1235,(R (R Z5264 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u44 Z2261 44),Z6164,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3121 u108 108),Z7117,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4905 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1393,Z5417,Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z6472,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),Z7337,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z677,(R Z5011 u76 76),Z677,Z677⟩,⟨(R Z1631 u24 24),Z5745,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u85 Z2733 85) 113),Z6670,(R u113 (R u85 Z2733 85) 113),(R u113 (R u85 Z2733 85) 113)⟩,⟨Z3505,(R Z7727 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R Z886 u20 20),(R Z5160 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2029,Z6026,Z2029,Z2029⟩,⟨(R u88 Z2903 88),(R (R Z6906 u82 82) u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u85 Z1057 85),(R (R Z5202 u20 20) u84 84),(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨(R Z2130 u106 106),(R Z6064 u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2984 42),(R Z6984 u94 94),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z271,(R Z4745 u76 76),Z271,Z271⟩,⟨Z1289,(R (R Z5304 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2347,(R Z6222 u82 82),Z2347,Z2347⟩,⟨Z3197,Z7159,Z3197,Z3197⟩⟩,⟨⟨Z480,(R (R (R Z4929 u20 20) u76 76) u84 84),Z480,Z480⟩,⟨(R (R Z1446 u76 76) u84 84),Z5540,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2545 49),(R Z6532 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),(R Z7591 u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z5053 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1798 100),(R Z5816 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2788,Z6730,Z2788,Z2788⟩,⟨Z3616,(R Z7767 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1100 u21 21) u24 24),(R (R (R Z5226 u20 20) u84 84) u102 102),(R (R Z1100 u21 21) u24 24),(R (R Z1100 u21 21) u24 24)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6098,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u63 Z3030 63),Z7026,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4782 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1305,Z5332,Z1305,Z1305⟩,⟨Z2363,Z6263,Z2363,Z2363⟩,⟨(R Z3226 u94 94),(R Z7234 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4950 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1509,Z5585,Z1509,Z1509⟩,⟨(R u113 Z2622 113),(R Z6563 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R Z7643 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),Z5074,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z5870,Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6821,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3663⟩⟩,⟨⟨⟨Z139,(R (R Z4211 u20 20) u84 84),Z139,Z139⟩,⟨(R u88 Z1211 88),(R (R Z5247 u20 20) u84 84),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3091 44),Z7059,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4857,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,(R Z5384 u102 102),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6412 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7270 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4991 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5700,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2681 100),Z6622,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3460,(R (R Z7691 u94 94) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z766 15),Z5127,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1944,Z5996,Z1944,Z1944⟩,⟨(R (R Z2885 u24 24) u40 40),Z6879,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3729⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4680,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1257,(R (R (R Z5277 u20 20) u84 84) u102 102),Z1257,Z1257⟩,⟨Z2316,(R Z6172 u82 82),Z2316,Z2316⟩,⟨(R u63 Z3125 63),(R Z7122 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4909 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,Z5486,Z1398,Z1398⟩,⟨(R u49 Z2518 49),Z6487,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R Z7353 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,(R (R Z5026 u76 76) u102 102),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5751,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u85 Z2744 85) 113),Z6695,(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,⟨Z3538,(R Z7733 u98 98),Z3538,Z3538⟩⟩,⟨⟨Z917,Z5167,Z917,Z917⟩,⟨(R u104 Z2064 104),Z6031,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2921 49),(R Z6915 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u20 20),Z5179,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6039,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6930,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4704,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1265,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1265,Z1265⟩,⟨Z2328,(R (R Z6190 u82 82) u94 94),Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z7129 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4916 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5521,Z1407,Z1407⟩,⟨(R u113 Z2528 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z7368,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z696,(R Z5034 u76 76),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5795 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,Z6707,Z2764,Z2764⟩,⟨Z3561,(R Z7745 u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1070 u81 81) 85),(R (R Z5208 u20 20) u84 84),(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6072,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨Z3004,(R Z6995 u98 98),Z3004,Z3004⟩⟩,⟨⟨Z284,Z4757,Z284,Z284⟩,⟨Z1294,(R (R Z5309 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2352,(R Z6231 u82 82),Z2352,Z2352⟩,⟨Z3202,Z7171,Z3202,Z3202⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4935 u20 20) u76 76) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u85 Z1491 85),(R Z5556 u102 102),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u49 Z2550 49),(R Z6540 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5059 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5829,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2802 u102 102),Z6747,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3632,Z7812,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4088 u76 76) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5232 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u42 Z2154 42),Z6106,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3051 127),(R Z7040 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4795,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1317,Z5350,Z1317,Z1317⟩,⟨Z2368,Z6279,Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R (R Z7242 u82 82) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4968 u76 76),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1514,Z5606,Z1514,Z1514⟩,⟨(R u113 Z2634 113),Z6571,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R Z7650 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),Z5102,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),Z5959,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6830 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4259,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1223 88),(R (R Z5255 u20 20) u84 84),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6148,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3108,Z7106,Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4877,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1375,Z5395,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6452 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7291 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5003 u76 76) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5723 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u84 84),Z6658,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3488,(R Z7702 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z788 79),(R Z5139 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2002 u40 40),Z6007,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2892 88),Z6893,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5189,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u42 Z2090 42),Z6054,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u113 Z2956 113),(R Z6971 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z258,Z4732,Z258,Z258⟩,⟨Z1280,(R (R Z5291 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2339,(R (R Z6195 u82 82) u98 98),Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R Z7135 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,Z5528,Z1424,Z1424⟩,⟨(R u113 Z2534 113),(R Z6512 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7577,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z706,(R Z5045 u76 76),Z706,Z706⟩,⟨(R Z1786 u36 36),(R Z5807 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2773,(R Z6714 u82 82),Z2773,Z2773⟩,⟨Z3589,(R Z7756 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1075 u81 81) 85),(R (R Z5218 u20 20) u84 84),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨(R u42 Z2141 42),Z6086,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3013,(R Z7000 u98 98),Z3013,Z3013⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4770 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1298,Z5313,Z1298,Z1298⟩,⟨Z2356,(R Z6250 u94 94),Z2356,Z2356⟩,⟨Z3211,(R (R Z7216 u82 82) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z512,(R Z4939 u76 76),Z512,Z512⟩,⟨Z1502,Z5563,Z1502,Z1502⟩,⟨(R u113 Z2572 113),(R Z6554 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R (R Z7633 u94 94) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5065 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5857,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2806,(R Z6762 u82 82),Z2806,Z2806⟩,⟨Z3641,Z7839,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4108 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u85 Z1158 85) 88),(R (R Z5236 u20 20) u84 84),(R u88 (R u85 Z1158 85) 88),(R u88 (R u85 Z1158 85) 88)⟩,⟨Z2215,Z6124,Z2215,Z2215⟩,⟨(R u127 Z3062 127),(R Z7044 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4815,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5364 u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2390,Z6290,Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R (R Z7249 u82 82) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4974 u76 76),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1518,Z5655,Z1518,Z1518⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3418,Z7665,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z759 15),Z5107,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1931,Z5968,Z1931,Z1931⟩,⟨Z2860,(R Z6836 u94 94),Z2860,Z2860⟩,Z3686⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4600 u102 102),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u88 Z1232 88),(R (R Z5260 u20 20) u84 84),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6159,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R Z3118 u108 108),Z7112,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u104 Z394 104),Z4894,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1389,Z5413,Z1389,Z1389⟩,⟨(R u104 Z2494 104),Z6462,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3260 127),Z7331,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5008 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z5731,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2727 113),Z6663,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R Z7711 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5146,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2009 104),Z6022,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2899 104),Z6900,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u85 Z1051 85),(R (R Z5196 u20 20) u84 84),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z2122,(R Z6060 u94 94),Z2122,Z2122⟩,⟨(R u42 Z2971 42),Z6979,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z267,(R Z4737 u76 76),Z267,Z267⟩,⟨(R Z1286 u81 81),(R (R Z5301 u20 20) u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2343,(R Z6210 u82 82),Z2343,Z2343⟩,⟨Z3175,Z7149,Z3175,Z3175⟩⟩,⟨⟨(R u42 Z472 42),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1442 u84 84),Z5536,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2542 49),(R Z6527 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z7587 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z715,(R Z5050 u76 76),Z715,Z715⟩,⟨Z1791,(R Z5813 u102 102),Z1791,Z1791⟩,⟨Z2778,Z6723,Z2778,Z2778⟩,⟨Z3613,(R Z7764 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z5222 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u42 Z2146 42),Z6094,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3017 u106 106),Z7014,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4778 u20 20) u84 84),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1302,Z5328,Z1302,Z1302⟩,⟨(R u42 Z2360 42),(R Z6256 u98 98),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3220,(R (R Z7227 u82 82) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z551 79),(R Z4946 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,Z5578,Z1506,Z1506⟩,⟨(R u49 Z2598 49),(R Z6559 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z7640 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5070 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,Z5863,Z1893,Z1893⟩,⟨(R u63 Z2815 63),Z6817,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4168,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1171 85),(R (R Z5244 u20 20) u84 84),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z2235,(R Z6131 u98 98),Z2235,Z2235⟩,⟨(R u44 Z3085 44),(R Z7051 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z349,Z4821,Z349,Z349⟩,⟨(R (R Z1339 u82 82) u94 94),Z5371,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6408 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z7255 u82 82) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4978 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1525,(R Z5676 u102 102),Z1525,Z1525⟩,⟨(R (R Z2672 u20 20) u36 36),Z6615,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3455,Z7685,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z763 15),Z5114,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1941,(R Z5988 u94 94),Z1941,Z1941⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6845 u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4644,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R (R Z5265 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6166,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R Z3122 u108 108),(R (R Z7118 u94 94) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4906 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1394,Z5420,Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z6479,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),Z7341,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z679,(R (R Z5021 u76 76) u102 102),Z679,Z679⟩,⟨(R u88 Z1649 88),Z5747,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,(R Z7728 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R Z887 u20 20),(R Z5161 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6027,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6907 u82 82) u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u85 Z1058 85),(R (R Z5204 u20 20) u84 84),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R Z2131 u106 106),Z6067,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,(R Z6989 u94 94),Z2992,Z2992⟩⟩,⟨⟨Z272,(R Z4747 u76 76),Z272,Z272⟩,⟨Z1290,(R (R Z5305 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2348,(R Z6226 u82 82),Z2348,Z2348⟩,⟨Z3198,Z7161,Z3198,Z3198⟩⟩,⟨⟨Z491,(R (R (R Z4931 u20 20) u76 76) u84 84),Z491,Z491⟩,⟨Z1447,Z5541,Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z6535 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3316,(R Z7593 u98 98),Z3316,Z3316⟩⟩,⟨⟨(R Z721 u94 94),(R Z5054 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1799 100),Z5823,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2790,(R Z6731 u82 82),Z2790,Z2790⟩,⟨Z3617,(R Z7768 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4049 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u85 Z1105 85) 88),(R (R Z5227 u20 20) u84 84),(R u88 (R u85 Z1105 85) 88),(R u88 (R u85 Z1105 85) 88)⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6099,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u63 Z3036 63),Z7031,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4783 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1306,Z5336,Z1306,Z1306⟩,⟨Z2364,Z6270,Z2364,Z2364⟩,⟨(R Z3227 u94 94),(R Z7236 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4951 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1510,Z5587,Z1510,Z1510⟩,⟨(R u113 Z2623 113),(R Z6564 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,(R Z7644 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),Z5076,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z5872,Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6823,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3665⟩⟩,⟨⟨⟨Z141,(R (R (R Z4217 u20 20) u84 84) u102 102),Z141,Z141⟩,⟨(R u88 Z1212 88),(R (R (R Z5249 u20 20) u84 84) u102 102),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2240 u108 108),Z6139,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,Z7067,Z3093,Z3093⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4868 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,(R Z5386 u102 102),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6444,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7282 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4996 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5703,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2684,Z6623,Z2684,Z2684⟩,⟨Z3462,(R (R Z7693 u94 94) u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z767 15),(R Z5129 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1948 u40 40),Z5998,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2886,(R Z6884 u82 82),Z2886,Z2886⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R (R (R Z5279 u20 20) u84 84) u102 102),Z1259,Z1259⟩,⟨Z2318,(R Z6182 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z7124 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4910 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5510,Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z6488,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z7359 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,(R (R Z5027 u76 76) u102 102),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5790 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u85 Z2745 85) 113),Z6698,(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,⟨Z3539,(R Z7738 u98 98),Z3539,Z3539⟩⟩,⟨⟨Z934,Z5168,Z934,Z934⟩,⟨(R u104 Z2065 104),Z6032,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2932 49),Z6919,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,Z5183,Z960,Z960⟩,⟨Z2083,Z6040,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6960 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4708,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1268,(R (R Z5288 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2329,(R (R Z6191 u82 82) u94 94),Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z7131 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4917 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R Z5523 u102 102),Z1410,Z1410⟩,⟨(R u113 Z2530 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7393,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z697,(R Z5035 u76 76),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5803 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2767,Z6708,Z2767,Z2767⟩,⟨Z3566,(R Z7746 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R Z1071 u81 81) 85),(R (R Z5211 u20 20) u84 84),(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6078,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3006,(R Z6997 u98 98),Z3006,Z3006⟩⟩,⟨⟨Z287,Z4760,Z287,Z287⟩,⟨Z1295,(R (R Z5310 u20 20) u84 84),Z1295,Z1295⟩,⟨(R u42 Z2353 42),(R Z6232 u82 82),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3203,Z7172,Z3203,Z3203⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4936 u20 20) u76 76) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1492,(R Z5558 u102 102),Z1492,Z1492⟩,⟨(R u49 Z2551 49),(R Z6546 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z7611,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5061 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5831,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2803 u102 102),(R Z6752 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3633,Z7813,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4092 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1153 u21 21) u24 24),(R (R Z5233 u20 20) u84 84),(R (R Z1153 u21 21) u24 24),(R (R Z1153 u21 21) u24 24)⟩,⟨(R u42 Z2156 42),Z6108,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3056 127),(R Z7041 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4797,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1318,Z5352,Z1318,Z1318⟩,⟨Z2377,Z6280,Z2377,Z2377⟩,⟨(R u63 Z3235 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z579,(R (R Z4970 u76 76) u102 102),Z579,Z579⟩,⟨Z1515,(R Z5621 u102 102),Z1515,Z1515⟩,⟨(R u113 Z2635 113),Z6579,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R Z7651 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),Z5103,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1922 u102 102),Z5960,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6831 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4385 u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5256 u20 20) u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u44 Z2248 44),Z6155,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3110,(R Z7107 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u88 Z391 88),Z4879,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1377,Z5404,Z1377,Z1377⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6454 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7292 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5004 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5724 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z6659,Z2700,Z2700⟩,⟨Z3489,(R Z7708 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z792 79),Z5140,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2004 104),Z6008,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6895,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5193 u20 20) u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u42 Z2093 42),Z6056,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u113 Z2958 113),(R Z6972 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z261,(R Z4733 u76 76),Z261,Z261⟩,⟨(R Z1282 u81 81),(R (R Z5298 u20 20) u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2340,(R (R Z6196 u82 82) u98 98),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R Z7136 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,(R (R (R Z4922 u20 20) u76 76) u84 84),Z455,Z455⟩,⟨Z1427,Z5531,Z1427,Z1427⟩,⟨(R u113 Z2535 113),(R Z6519 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R (R Z7578 u94 94) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z708,(R Z5046 u76 76),Z708,Z708⟩,⟨(R Z1787 u36 36),(R Z5810 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2775,Z6719,Z2775,Z2775⟩,⟨Z3591,(R Z7757 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5219 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u42 Z2142 42),Z6087,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3014 u106 106),Z7010,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4772 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1299,Z5314,Z1299,Z1299⟩,⟨Z2357,(R Z6252 u94 94),Z2357,Z2357⟩,⟨Z3214,(R (R Z7217 u82 82) u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z518 15),(R Z4941 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,Z5565,Z1503,Z1503⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6555 u98 98),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3352,(R Z7635 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5067 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z5858,Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6806,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3642,Z7842,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4112 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u85 Z1159 85) 88),(R (R (R Z5238 u20 20) u84 84) u102 102),(R u88 (R u85 Z1159 85) 88),(R u88 (R u85 Z1159 85) 88)⟩,⟨Z2229,(R Z6127 u94 94),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z7045 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4817 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5367,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6292,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),(R (R Z7251 u82 82) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4975 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1519,Z5657,Z1519,Z1519⟩,⟨(R Z2669 u20 20),Z6600,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3433,Z7674,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z760 15),Z5109,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1932,Z5980,Z1932,Z1932⟩,⟨Z2870,(R Z6837 u94 94),Z2870,Z2870⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4616 u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5262 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6160,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3119,Z7114,Z3119,Z3119⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4899,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1390,Z5414,Z1390,Z1390⟩,⟨(R u104 Z2495 104),Z6463,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3261 127),(R Z7332 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R Z5009 u76 76),Z669,Z669⟩,⟨Z1629,Z5739,Z1629,Z1629⟩,⟨(R u113 Z2731 113),Z6664,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R Z7720 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5147,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2010 104),Z6023,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2900 88),(R Z6901 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1052 85),(R (R Z5197 u20 20) u84 84),(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z2125,(R Z6062 u98 98),Z2125,Z2125⟩,⟨(R u42 Z2977 42),Z6980,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z268,(R Z4740 u76 76),Z268,Z268⟩,⟨(R Z1287 u81 81),(R (R Z5302 u20 20) u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2344,(R Z6212 u82 82),Z2344,Z2344⟩,⟨Z3177,Z7150,Z3177,Z3177⟩⟩,⟨⟨(R u42 Z475 42),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5537,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2543 49),(R Z6528 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z7588 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z5051 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1796 100),(R Z5814 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2779,Z6725,Z2779,Z2779⟩,⟨Z3614,(R Z7765 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R (R Z5223 u20 20) u84 84),Z1096,Z1096⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6095,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3018,Z7015,Z3018,Z3018⟩⟩,⟨⟨Z300,(R (R Z4780 u20 20) u84 84),Z300,Z300⟩,⟨Z1303,Z5329,Z1303,Z1303⟩,⟨(R u42 Z2361 42),Z6260,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3224,(R (R Z7228 u82 82) u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z555 79),(R Z4947 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,Z5581,Z1507,Z1507⟩,⟨(R u49 Z2610 49),(R Z6560 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,(R Z7641 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5071 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,Z5864,Z1894,Z1894⟩,⟨(R u63 Z2826 63),(R Z6818 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4184,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1174,(R (R Z5245 u20 20) u84 84),Z1174,Z1174⟩,⟨(R Z2236 u108 108),(R Z6132 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R Z7052 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z353,Z4845,Z353,Z353⟩,⟨(R (R Z1340 u82 82) u94 94),Z5372,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6410 u98 98),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R (R Z7256 u82 82) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4980 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1526,(R Z5679 u102 102),Z1526,Z1526⟩,⟨(R (R Z2673 u20 20) u36 36),Z6616,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3456,Z7687,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z764 15),Z5115,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1942,(R Z5991 u98 98),Z1942,Z1942⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6846 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4648,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1247,(R (R Z5266 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2295,Z6168,Z2295,Z2295⟩,⟨(R Z3123 u108 108),(R Z7119 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4907 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5475 u102 102),Z1395,Z1395⟩,⟨(R u49 Z2514 49),Z6482,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z7350 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R (R Z5023 u76 76) u102 102),Z688,Z688⟩,⟨(R u88 Z1650 88),Z5748,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R u85 Z2739 85) 113),Z6691,(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,⟨Z3528,(R Z7730 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R Z888 u20 20),(R Z5164 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6028,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6909 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1059 85),(R (R Z5205 u20 20) u84 84),(R u85 Z1059 85),(R u85 Z1059 85)⟩,⟨(R Z2133 u106 106),Z6068,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2995,(R Z6990 u94 94),Z2995,Z2995⟩⟩,⟨⟨Z273,(R Z4749 u76 76),Z273,Z273⟩,⟨Z1291,(R (R Z5306 u20 20) u84 84),Z1291,Z1291⟩,⟨(R u42 Z2349 42),(R Z6227 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3199,Z7162,Z3199,Z3199⟩⟩,⟨⟨Z502,(R (R (R Z4932 u20 20) u76 76) u84 84),Z502,Z502⟩,⟨Z1470,(R Z5551 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z6536 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z7594 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z722 u94 94),(R Z5056 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1800 100),Z5824,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2797,(R Z6737 u94 94),Z2797,Z2797⟩,⟨Z3618,Z7774,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4052 u76 76),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u88 (R u85 Z1106 85) 88),(R (R Z5229 u20 20) u84 84),(R u88 (R u85 Z1106 85) 88),(R u88 (R u85 Z1106 85) 88)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z6102 u82 82),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u127 Z3045 127),Z7032,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4785,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1307,Z5337,Z1307,Z1307⟩,⟨(R u42 Z2365 42),Z6271,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3228 u94 94),(R Z7237 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z567,(R Z4958 u76 76),Z567,Z567⟩,⟨Z1511,Z5597,Z1511,Z1511⟩,⟨(R u113 Z2624 113),(R Z6566 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,(R Z7646 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),Z5077,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1912,Z5955,Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6825,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3666⟩⟩,⟨⟨⟨Z146,(R (R (R Z4219 u20 20) u84 84) u102 102),Z146,Z146⟩,⟨(R u88 Z1216 88),(R (R Z5250 u20 20) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2241,Z6140,Z2241,Z2241⟩,⟨Z3099,Z7095,Z3099,Z3099⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4870 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1369,(R Z5388 u102 102),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6446,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7287 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4997 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5719 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2685 100),Z6624,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3464,(R (R Z7694 u94 94) u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z768 15),Z5132,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1950 u40 40),Z5999,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2888 104),Z6889,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3733⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4688,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1260,(R (R (R Z5281 u20 20) u84 84) u102 102),Z1260,Z1260⟩,⟨Z2319,(R Z6184 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z7125 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4912 u76 76) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,Z5515,Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6491,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z7360 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,(R (R Z5028 u76 76) u102 102),Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z6699,Z2753,Z2753⟩,⟨Z3540,(R Z7739 u98 98),Z3540,Z3540⟩⟩,⟨⟨Z935,Z5169,Z935,Z935⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6034 u82 82),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2940 113),Z6920,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27169 ok27169)
