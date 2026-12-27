import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s25423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080144436) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 8265123228703135580212) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 945866978798223434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781975) (lf 7248511012) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 810733698323546136) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 9150593986731289870426) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951430) (lf 7231889363602151653384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056415) (lf 882806688208945208) (lf 2056415) (lf 2056415))) (node (node (lf 1543675923) (lf 1135030259721961496) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 122604942589964) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 6936723446222775697420) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 134148204101736) (lf 3195173) (lf 3195173))) (node (node (lf 33537050976269) (lf 102266795671606) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198964) (lf 882810541734133802) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040943791) (lf 828743701471100948) (lf 16040943791) (lf 16040943791)) (lf 3408225))) (node (node (node (lf 1597587) (lf 16643981379) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 963882476215304256) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 14966128732) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754200477880) (lf 7231952432688632627242) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9887797105876965343236) (lf 14362001432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286643) (lf 765686709819359240) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 828737104401334280) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657838145) (lf 101162318266424) (lf 8657838145) (lf 8657838145))) (node (node (lf 83417800140907063963435012) (lf 810733699129049116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 891817739512496148) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047258149) (lf 7305757406889440149516) (lf 7047258149) (lf 7047258149)) (lf 3408183)) (node (node (lf 720662262378037388) (lf 14630469696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705568800) (lf 882806686598291512) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255348851) (lf 9002893894868871446548) (lf 8255348851) (lf 8255348851)) (lf 3457393))) (node (node (node (lf 10000375941) (lf 819734300642705424) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 8043708269816829296716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101190289) (lf 7231754255613330292744) (lf 15101190289) (lf 15101190289)) (node (lf 2072701) (lf 828760195219259442) (lf 2072701) (lf 2072701))) (node (node (lf 1140973579) (lf 918834384642424856) (lf 1140973579) (lf 1140973579)) (node (lf 33538661720085) (lf 105012488011784) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057741) (lf 882780300735184904) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 103361073086524) (lf 3211529) (lf 3211529))) (node (node (lf 14429642899) (lf 7896134290838605381660) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 93464864047140) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 909804097791148044) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 1319063) (lf 119861129461846) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 891820484734795844) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007157) (lf 93465468026916) (lf 2007157) (lf 2007157)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 138548129792016) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 8855401038958056620110) (lf 11745452199) (lf 11745452199)) (node (lf 16309215443) (lf 666607518889443336) (lf 16309215443) (lf 16309215443)) (node (lf 139105000128700) (lf 97863783383090) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1224996691971784712) (lf 1008918473160097816) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 846777897163571348) (lf 860288693293219852) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1827031) (lf 1098953083654602760) (lf 1827031) (lf 1827031)) (node (lf 3227925) (lf 1098986069003436100) (lf 3227925) (lf 3227925))) (node (node (lf 3959660571) (lf 113261375242286) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 14966128676) (lf 68723839311931) (lf 68723839311931)) (node (lf 68726792478797) (lf 747678908983590932) (lf 68726792478797) (lf 68726792478797)) (lf 3539279)) (node (node (lf 6509830173) (lf 819754092523339828) (lf 6509830173) (lf 6509830173)) (node (lf 860169) (lf 1098986069003329604) (lf 860169) (lf 860169)) (node (lf 16712114357) (lf 101162317971492) (lf 16712114357) (lf 16712114357)) (lf 548888)))) (node (node (node (node (lf 155659) (lf 12482797626) (lf 155659) (lf 155659)) (node (lf 1315106070263537698) (lf 1116992771199598646) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 51132458688581) (lf 122609103339594) (lf 51132458688581) (lf 51132458688581)) (node (lf 2039929) (lf 6936777503711955402790) (lf 2039929) (lf 2039929))) (node (node (lf 13624254603) (lf 963856087935844376) (lf 13624254603) (lf 13624254603)) (node (lf 102816619602099) (lf 14966128703) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 6936777487219280986120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023615) (lf 7453376419664914595896) (lf 2023615) (lf 2023615))) (node (node (lf 3422740499) (lf 100066027552796) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 1098955282677751820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 801717706465624076) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 85835946946058649289785356) (lf 123157516910646) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 1098983323848310826) (lf 1564735) (lf 1564735)) (node (lf 8855513644349823500462) (lf 7231970434992514236436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 102265520652346) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1117004865827602496) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339945998) (lf 7248609375) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389615675) (lf 9002839863767970807850) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321394720907) (lf 16643981336) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834789) (lf 860290892048072712) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 7231970428395444469768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018097) (lf 1098979471933669432) (lf 17249018097) (lf 17249018097))) (node (node (lf 10182836931262867980292) (lf 8264952078723155656732) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511308765289750364184) (lf 909808494965243924) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7852564549) (lf 846753702739410956) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 846764701413179532) (lf 16912449600) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 680003) (lf 101162049855544) (lf 680003) (lf 680003)) (node (lf 7986896947) (lf 909808495569223700) (lf 7986896947) (lf 7986896947)) (lf 3178869))) (node (node (node (lf 1105927) (lf 702640711002193936) (lf 1105927) (lf 1105927)) (node (lf 129205167022219) (lf 8855401037858544992332) (lf 129205167022219) (lf 129205167022219)) (node (lf 16175079569) (lf 630578721601978376) (lf 16175079569) (lf 16175079569)) (node (lf 68727329366077) (lf 846774593728774194) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3154239495) (lf 1135007169977434136) (lf 3154239495) (lf 3154239495)) (node (lf 93091568025198314593337380) (lf 74773770788872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861196) (lf 891787499989942280) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3195149) (lf 891820484533469252) (lf 3195149) (lf 3195149))) (node (node (lf 963870385950048390) (lf 9150548916650155622428) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393259) (lf 107764957872164) (lf 138001394393259) (lf 138001394393259)) (node (lf 8121098345) (lf 76973062553612) (lf 8121098345) (lf 8121098345)) (lf 3227973)) (node (node (lf 1269911) (lf 123159932829786) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 1004413780731969604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13724936103172250681396) (lf 891810587452260388) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3383707))) (node (node (node (lf 1122313) (lf 7896125277042280857616) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 8855419053356566134862) (lf 16040452263) (lf 16040452263)) (node (lf 16443400389) (lf 828737101985251336) (lf 16443400389) (lf 16443400389)) (node (lf 1007727) (lf 1098976173398786098) (lf 1007727) (lf 1007727))) (node (node (lf 9731956873) (lf 981897974504865816) (lf 9731956873) (lf 9731956873)) (node (lf 1098981675520925844) (lf 1004410478438940684) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 17248821409) (lf 6936642381429482881036) (lf 17248821409) (lf 17248821409)) (node (lf 3424537) (lf 108858899759174) (lf 3424537) (lf 3424537))) (node (node (lf 10537361555) (lf 136351119769646) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 860285396503117862) (lf 35738221977629) (lf 35738221977629)) (node (lf 13429734148749317144652) (lf 6936777493816350752788) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293523)) (node (node (lf 4362346513) (lf 9297978767246163886132) (lf 4362346513) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 945864779774967878) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443547829) (lf 103361072824356) (lf 16443547829) (lf 16443547829)) (lf 117660831105048)))) (node (node (node (node (lf 1204357) (lf 13691543628) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 9150593966940080570422) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 115455097012306) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121032761) (lf 9002839861568947552294) (lf 8121032761) (lf 8121032761))) (node (node (lf 13624369291) (lf 1134992876326060056) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 1004379691844468744) (lf 102816619585683) (lf 102816619585683)) (node (lf 991319) (lf 801715506637062152) (lf 991319) (lf 991319)) (node (lf 8658067569) (lf 9002902921859335503928) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013707411) (lf 113260167282716) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 860280997248581652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 7305739392490930634764) (lf 1925315) (lf 1925315)) (lf 3244331)) (node (node (lf 86322065875085) (lf 12482773050) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 882803389875388466) (lf 516143) (lf 516143)) (node (lf 1657386792662171752) (lf 846758099980615700) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 1008923977362178134) (lf 2483134469) (lf 2483134469)) (node (lf 1368201) (lf 1008919572671742016) (lf 1368201) (lf 1368201)) (node (lf 13893197967) (lf 134155384815720) (lf 13893197967) (lf 13893197967)) (node (lf 16980599019) (lf 909820590197129258) (lf 16980599019) (lf 16980599019))) (node (node (lf 112710479126669) (lf 918833285130780696) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 891817738707189768) (lf 64324987412517) (lf 64324987412517)) (node (lf 1126021967331803290) (lf 846751502910849032) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195139) (lf 882808888037507132) (lf 3195139) (lf 3195139))) (node (node (lf 12147990677) (lf 9150422815860589019164) (lf 12147990677) (lf 12147990677)) (node (lf 16711622837) (lf 105013293416468) (lf 16711622837) (lf 16711622837)) (node (lf 16376438980) (lf 7453367388276404027404) (lf 16376438980) (lf 16376438980)) (lf 3522875)) (node (node (lf 778273) (lf 123158993305676) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 882808887433527356) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 1098959680724238356) (lf 16846332147) (lf 16846332147)) (lf 3342709))) (node (node (node (lf 2617434119) (lf 9664200720) (lf 2617434119) (lf 2617434119)) (node (lf 1053944578863022218) (lf 8855419052257054507084) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131956429406352) (lf 6567707497755597504520) (lf 131956429406352) (lf 131956429406352)) (node (lf 114852675792889672658288700) (lf 9002893911361545863218) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892706443) (lf 117653516058648) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025331) (lf 1098983321566609416) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839492374438441746460) (lf 909801898499457032) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3326221) (lf 909834883848290372) (lf 3326221) (lf 3326221))) (node (node (lf 31337759285257) (lf 9150593952646429409308) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 122608834625572) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315742763) (lf 846758097832935444) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 1237135) (lf 131956428636256) (lf 1237135) (lf 1237135)) (node (lf 7047012421) (lf 107758515617860) (lf 7047012421) (lf 7047012421)) (node (lf 139104933028083) (lf 1098976173398310948) (lf 139104933028083) (lf 139104933028083)) (lf 1335363))) (node (node (node (lf 9739988966106397196292) (lf 7896134284241535614992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433745) (lf 9298167932724164952142) (lf 1433745) (lf 1433745)) (node (lf 16376283332) (lf 909801896485879816) (lf 16376283332) (lf 16376283332)) (node (lf 115457138689183988937637950) (lf 7748479288848530505784) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731940489) (lf 1008923970718318616) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258023) (lf 909804096918732812) (lf 65424633258023) (lf 65424633258023)) (node (lf 827459) (lf 9002677717688710758412) (lf 827459) (lf 827459)) (node (lf 3473693) (lf 111057654480970) (lf 3473693) (lf 3473693))) (node (node (lf 12550627475) (lf 12080119860) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767516) (lf 909832139229970470) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7584211047) (lf 801722103706828820) (lf 7584211047) (lf 7584211047)) (lf 3490139)) (node (node (lf 15100813469) (lf 1116991671687970868) (lf 15100813469) (lf 15100813469)) (node (lf 129206509478091) (lf 122608834805830) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121147447) (lf 107759119400996) (lf 8121147447) (lf 8121147447)) (lf 136352529055768)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8265069188806141919290) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 115455969452114) (lf 59928551661581) (lf 59928551661581)) (node (lf 140754200477940) (lf 1098969576328986662) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 42333143932939) (lf 12482723864) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929043885775664726162) (lf 105012487553032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794649) (lf 6936804508817045258248) (lf 794649) (lf 794649)) (node (lf 8658034785) (lf 9002920936257845018680) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161436819) (lf 131951865233436) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 860290892853379092) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 828739304229896204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419)) (node (node (lf 103914654638229) (lf 136351925076026) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806208975238779568160) (lf 105015306682418) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1974511) (lf 7305793440084505690132) (lf 1974511) (lf 1974511)) (lf 3260781))) (node (node (node (lf 4630814725) (lf 1117015865977405536) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1117015860944044096) (lf 1400875) (lf 1400875)) (node (lf 15101190349) (lf 630578717038575624) (lf 15101190349) (lf 15101190349)) (node (lf 16846315707) (lf 6936804531906789441586) (lf 16846315707) (lf 16846315707))) (node (node (lf 918813498284261508) (lf 1116991671687872536) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524332597) (lf 1004413776705437704) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555816989) (lf 7305793433487435923464) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 891816087292264508) (lf 3285391) (lf 3285391))) (node (node (lf 3691192343) (lf 7896125283639350624284) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 81371108990996) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 891789699013197836) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 778263) (lf 123159127523406) (lf 778263) (lf 778263)) (node (lf 13758931077) (lf 105015977771068) (lf 13758931077) (lf 13758931077)) (node (lf 16577880243) (lf 828753594659684388) (lf 16577880243) (lf 16577880243)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 119856431841296) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 9150666036628746534988) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470404365078690807826) (lf 7305577260705321746440) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754468946164) (lf 909824987438334002) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 7600842263877932630150) (lf 136347495432216) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447573) (lf 105012755988492) (lf 103916265447573) (lf 103916265447573)) (node (lf 778327) (lf 74774039199752) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 107759388033092) (lf 3457297) (lf 3457297))) (node (node (lf 3825410057) (lf 100067235512366) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 12818546724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250187) (lf 81370840072212) (lf 16846250187) (lf 16846250187)) (lf 3342667)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (node (lf 7047012361) (lf 107764958199876) (lf 7047012361) (lf 7047012361)) (node (lf 16980582645) (lf 909828284765110308) (lf 16980582645) (lf 16980582645)) (lf 927831143100301328))) (node (node (node (lf 2885787659) (lf 8855401004873196158992) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 9150593984532266614870) (lf 1466419) (lf 1466419)) (node (lf 16376168596) (lf 1098953083654012936) (lf 16376168596) (lf 16376168596)) (node (lf 2105567) (lf 9002857885863061717048) (lf 2105567) (lf 2105567))) (node (node (lf 10805715081) (lf 1117012562409111576) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730988573316399126) (lf 105012756447244) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 876611) (lf 76972793561100) (lf 876611) (lf 876611)) (node (lf 3473695) (lf 115455700992082) (lf 3473695) (lf 3473695))) (node (node (lf 14698373275) (lf 123157382692916) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021045) (lf 122606687420454) (lf 139100906021045) (lf 139100906021045)) (node (lf 16175194347) (lf 6936804515414115024916) (lf 16175194347) (lf 16175194347)) (lf 3277149)) (node (node (lf 303139) (lf 8265069185507607035956) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 108864469827654) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130775) (lf 1098987168514752548) (lf 16712130775) (lf 16712130775)) (lf 963877533110681628))))) (node (node (node (node (node (lf 155653) (lf 12215148598) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 9298167918430513791028) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 111057050501194) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781943) (lf 7248609316) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 819740897712504856) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 9298167939321234718810) (lf 63225878470707) (lf 63225878470707)) (node (lf 999917328870719638) (lf 7453250292487068925960) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056383) (lf 882806689014251576) (lf 2056383) (lf 2056383))) (node (node (lf 1812111379) (lf 1135043453861691416) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 76973062479884) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 7231871351402665394188) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 51129237020685) (lf 12214337590) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429913244) (lf 882798991828877354) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040911055) (lf 828743702276407316) (lf 16040911055) (lf 16040911055)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 16644595832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 981896874993221696) (lf 12282290311) (lf 12282290311)) (node (lf 13758931085) (lf 7248535644) (lf 13758931085) (lf 13758931085)) (node (lf 140754200461496) (lf 828755796099006506) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 9887797112474236461066) (lf 14630469656) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339638579237) (lf 860285394489851912) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978123) (lf 828737105206640648) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050873) (lf 1098979471933538360) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182728842672787832836) (lf 7527082315773431414812) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023605) (lf 891794096455729172) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852630117) (lf 7453331359479384997900) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 846764701413228692) (lf 15033172032) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 565315) (lf 882810542673657912) (lf 565315) (lf 565315)) (node (lf 7852679251) (lf 891794097059708948) (lf 7852679251) (lf 7852679251)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 79169132363792) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 8265069198701746569292) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079629) (lf 7305541231908302716936) (lf 16175079629) (lf 16175079629)) (node (lf 70926889558125) (lf 9002839868166017318962) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1140973575) (lf 981884780365135896) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299813) (lf 74773166784520) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555702301) (lf 882780301003620360) (lf 53332555702301) (lf 53332555702301)) (node (lf 3227913) (lf 103361341521980) (lf 3227913) (lf 3227913))) (node (node (lf 12282159239) (lf 8043744272225569259548) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 105015306240036) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 945832894541742092) (lf 15503777959) (lf 15503777959)) (lf 3522881)) (node (node (lf 1319055) (lf 123159664394326) (lf 1319055) (lf 1319055)) (node (lf 127008023044231) (lf 1004411581708681284) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727597867061) (lf 828760191729549348) (lf 68727597867061) (lf 68727597867061)) (lf 3506557))) (node (node (node (lf 13355901063) (lf 7527091316375616405520) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 9150548944137946316878) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 9002677715489687502856) (lf 14430134419) (lf 14430134419)) (node (lf 140754468896956) (lf 1098976173398655026) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1224996691971768328) (lf 1117004865827602456) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1098981675520925874) (lf 860290892316508172) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1827023) (lf 666609713080860684) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 909835983359918150) (lf 3277077) (lf 3277077))) (node (node (lf 6107144219) (lf 117659421818926) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 12818677796) (lf 33539064504349) (lf 33539064504349)) (node (lf 68727060930637) (lf 7231889370199221420052) (lf 68727060930637) (lf 68727060930637)) (lf 3162451)) (node (node (lf 2214797329) (lf 7527091336166825705524) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 909835989198389318) (lf 1663051) (lf 1663051)) (node (lf 16980549861) (lf 1098979471933243428) (lf 16980549861) (lf 16980549861)) (lf 1597464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1335360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 1135007169977516086) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928551710789) (lf 111057922941002) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121131113) (lf 7231925408891845099558) (lf 8121131113) (lf 8121131113))) (node (node (lf 11476787339) (lf 981870486713761816) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 134153237332063) (lf 100617462112403) (lf 100617462112403)) (node (lf 794711) (lf 7231925392399170682888) (lf 794711) (lf 794711)) (node (lf 9445859000902036996286) (lf 891813887463702584) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570453523) (lf 102265050841116) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 105013292859412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 9002812825677532119052) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 131953610063926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 860288695843356722) (lf 532543) (lf 532543)) (node (lf 1974385) (lf 7305757411287486660628) (lf 1974385) (lf 1974385)) (lf 3228003))) (node (node (node (lf 2483101701) (lf 131952334995520) (lf 2483101701) (lf 2483101701)) (node (lf 127005338427527) (lf 1135019264605519936) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339913230) (lf 14966161512) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332411) (lf 7231970447087142141994) (lf 8255332411) (lf 8255332411))) (node (node (lf 112709673787531) (lf 16912449560) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661834773) (lf 882810539452432392) (lf 33538661834773) (lf 33538661834773)) (node (lf 1126021967331868874) (lf 7305757404690416893960) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249018081) (lf 7305793462074738245692) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182836931263069331460) (lf 819740898383806492) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416639157) (lf 945837291984273428) (lf 12416639157) (lf 12416639157)) (node (lf 7852564517) (lf 846753703007846412) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 270363) (lf 113263388508236) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 122607895380024) (lf 1614019) (lf 1614019)) (node (lf 8255332435) (lf 9002920916466635718676) (lf 8255332435) (lf 8255332435)) (lf 3228021))) (node (node (node (lf 2617319431) (lf 95667175669776) (lf 2617319431) (lf 2617319431)) (node (lf 837765199679471754) (lf 9150548943038434689100) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131956429406412) (lf 630578721870413832) (lf 131956429406412) (lf 131956429406412)) (node (lf 68727329235005) (lf 9002857882564526833714) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5301985295) (lf 102258876825624) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 122604674154504) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839366271999406604316) (lf 891787500258377736) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3244301) (lf 891820485338775620) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 9298122869240100470812) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 107758515421220) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860044900) (lf 1098955282677825548) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260741)) (node (node (lf 1269903) (lf 131956025983066) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 945863686705791044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13724918087124272316468) (lf 97862709297188) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3408255))) (node (node (node (lf 1140924423) (lf 8043699229632225706000) (lf 1140924423) (lf 1140924423)) (node (lf 16040452239) (lf 9150566958536455831630) (lf 16040452239) (lf 16040452239)) (node (lf 14161584277) (lf 846751500763168776) (lf 14161584277) (lf 14161584277)) (node (lf 1007711) (lf 7231970454783723536440) (lf 1007711) (lf 1007711))) (node (node (lf 1187983) (lf 1008919572671741976) (lf 1187983) (lf 1187983)) (node (lf 1499191) (lf 891817738975625228) (lf 1499191) (lf 1499191)) (node (lf 140752589668512) (lf 7231790286609372577804) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490073) (lf 1098987168515031110) (lf 3490073) (lf 3490073))) (node (node (lf 10537361547) (lf 138550143057966) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 860288695038050342) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429788193594314408012) (lf 7231925398996240449556) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342675)) (node (node (lf 6509830161) (lf 8264979113515059462196) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 1004418178912763974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9298276040563618513076) (lf 1098981670956531748) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 119859854393368)))) (node (node (node (node (lf 1335429) (lf 13825761358) (lf 1335429) (lf 1335429)) (node (lf 30239724199943) (lf 1008908577555349562) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710733) (lf 115461539561554) (lf 59928551710733) (lf 59928551710733)) (node (lf 113643749955258445950943288) (lf 846767996659007526) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624500363) (lf 11677319192) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 860268901815189512) (lf 133603213631667) (lf 133603213631667)) (node (lf 712729) (lf 801715507442368520) (lf 712729) (lf 712729)) (node (lf 8658067553) (lf 909828285973217336) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 765693306889125908) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 7453313345080875483148) (lf 1925283) (lf 1925283)) (lf 3309867)) (node (node (lf 103914386186389) (lf 112162668904506) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 891817741525762098) (lf 1564859) (lf 1564859)) (node (lf 1657395039200723052) (lf 846758100785922068) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 1117010368419266646) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 981902372551442496) (lf 12416508041) (lf 12416508041)) (node (lf 16040714439) (lf 134153237332076) (lf 16040714439) (lf 16040714439)) (node (lf 16980599003) (lf 93465468436522) (lf 16980599003) (lf 16980599003))) (node (node (lf 112710479093893) (lf 927840484519739416) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 891787499385962504) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 846751503716155400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 882808888305942588) (lf 3219847) (lf 3219847))) (node (node (lf 12147925125) (lf 918820090991345692) (lf 12147925125) (lf 12147925125)) (node (lf 136351858475188) (lf 81370840555540) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892455) (lf 882782498953134092) (lf 1892455) (lf 1892455)) (lf 3178813)) (node (node (lf 221207) (lf 131955086458956) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 909830485197799484) (lf 1613893) (lf 1613893)) (node (lf 16443662547) (lf 81371109064724) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 112159850332176) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 9298140910026889052236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429389968) (lf 6789068426640514777096) (lf 131956429389968) (lf 131956429389968)) (node (lf 114852675792889672121417788) (lf 891810588928819250) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745222791) (lf 119852807749656) (lf 11745222791) (lf 11745222791)) (node (lf 103915996995733) (lf 1098953083654496264) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826911) (lf 909801898767892488) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 909834884116725828) (lf 3375377) (lf 3375377))) (node (node (lf 1677893641) (lf 9298167905236374257692) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029098) (lf 111063492804644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181262891) (lf 882786895388770324) (lf 7181262891) (lf 7181262891)) (lf 3162443)) (node (node (lf 1564823) (lf 136354475212896) (lf 1564823) (lf 1564823)) (node (lf 4765294601) (lf 107764958167108) (lf 4765294601) (lf 4765294601)) (node (lf 16712114419) (lf 846777889042399268) (lf 16712114419) (lf 16712114419)) (lf 89619861536784))) (node (node (node (lf 79174032212100) (lf 8043708236831480463376) (lf 79174032212100) (lf 79174032212100)) (node (lf 1974447) (lf 8265123247394833252438) (lf 1974447) (lf 1974447)) (node (lf 14094467220) (lf 74772964999176) (lf 14094467220) (lf 14094467220)) (node (lf 2105595) (lf 846777891189915704) (lf 2105595) (lf 2105595))) (node (node (lf 10805715085) (lf 1117010363385823256) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 1004413776973873164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876647) (lf 801717702841630732) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 111057922916426) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 112162266251316) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 945860936248999974) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7584211023) (lf 801722104512135188) (lf 7584211023) (lf 7584211023)) (lf 3539291)) (node (node (lf 15100813457) (lf 7896125296833490157620) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 108864469794886) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986667575) (lf 107759387836452) (lf 7986667575) (lf 7986667575)) (lf 138551552344088)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 9298167921729048674362) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468941) (lf 1098993770618060882) (lf 59929625468941) (lf 59929625468941)) (node (lf 1153058410315284664) (lf 6936777505910978658346) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 42333143965709) (lf 524312) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061900174174208146) (lf 122604673597448) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120967193) (lf 7231952413996934955016) (lf 8120967193) (lf 8120967193)) (node (lf 8658034753) (lf 945857082992246840) (lf 8658034753) (lf 8658034753))) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 846758100181942292) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315726437) (lf 828739304498331660) (lf 7315726437) (lf 7315726437)) (lf 3309875)) (node (node (lf 103914654638221) (lf 138550948364346) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705601592) (lf 122607492726834) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2105585) (lf 7453367392674450538516) (lf 2105585) (lf 2105585)) (lf 3342701))) (node (node (node (lf 9463472261) (lf 1117024659922944112) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 1135030259721961536) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174932173) (lf 6567671468958578475016) (lf 16174932173) (lf 16174932173)) (node (lf 16846250203) (lf 7231952437086679138354) (lf 16846250203) (lf 16846250203))) (node (node (lf 918820095555379338) (lf 1135006070465789976) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339638464533) (lf 945860934235734024) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605901) (lf 7453367386077380771848) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293443) (lf 909830484996472892) (lf 3293443) (lf 3293443))) (node (node (lf 5838675991) (lf 8043699236229295472668) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 1098983322371915796) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 891789699281633292) (lf 16040911047) (lf 16040911047)) (lf 3408193)) (node (node (lf 778255) (lf 131955220676686) (lf 778255) (lf 778255)) (node (lf 1026932878448541828) (lf 103361073111100) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846315731) (lf 846767993437601828) (lf 16846315731) (lf 16846315731)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 9298276018015710412876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470512451469747699730) (lf 7453151213295266594824) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153060609606975676) (lf 909824988243640370) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1187857) (lf 138546787123224) (lf 1187857) (lf 1187857)) (node (lf 134702859493557) (lf 76972189581324) (lf 134702859493557) (lf 134702859493557)) (node (lf 778319) (lf 1098953083654471688) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 1098986069003305028) (lf 3490065) (lf 3490065))) (node (node (lf 84626873552489231146975240) (lf 102266258800686) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 6376095780) (lf 1548349) (lf 1548349)) (node (lf 16846250155) (lf 81371108507668) (lf 16846250155) (lf 16846250155)) (lf 3359055)) (node (node (lf 2214830105) (lf 138555109113976) (lf 2214830105) (lf 2214830105)) (node (lf 860229) (lf 107759388057668) (lf 860229) (lf 860229)) (node (lf 139104933028021) (lf 945857082320945188) (lf 139104933028021) (lf 139104933028021)) (lf 1080953530431176720))) (node (node (node (lf 5033271307) (lf 9298122862643030704144) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 9298167937122211463254) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 7231871349203642138632) (lf 1761367) (lf 1761367)) (node (lf 2105535) (lf 7305793459875714990136) (lf 2105535) (lf 2105535))) (node (node (lf 1187977) (lf 1135026961187029016) (lf 1187977) (lf 1187977)) (node (lf 101717107957927) (lf 76972190040076) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 76973061996556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 115455969525842) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 105014501408806) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175194343) (lf 7231952420594004721684) (lf 16175194343) (lf 16175194343)) (lf 3293533)) (node (node (lf 319523) (lf 9298086853637220974644) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 108858899685446) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712130743) (lf 111057654333476) (lf 16712130743) (lf 16712130743)) (lf 11678277678))))) (node (node (node (node (node (lf 90119) (lf 12214362166) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 918834384642506806) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 111063493050442) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577650871) (lf 134148204068900) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403029131) (lf 837755296490422296) (lf 10403029131) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 9298276029010826690656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 765686709618032648) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023663) (lf 882806689282687032) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 95667980976156) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 122604942622732) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 765688909446594572) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 51131384569877) (lf 112162400469046) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150198940) (lf 93464864456746) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911023) (lf 828743702544842772) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 1008918473160097856) (lf 15503646887) (lf 15503646887)) (node (lf 112713499443340) (lf 134148203995228) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056315) (lf 828755796904312874) (lf 2056315) (lf 2056315))) (node (node (lf 9887797112474035109892) (lf 15033171992) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579221) (lf 860288693024784392) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398212635) (lf 828737105475076104) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050865) (lf 101162318364728) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182836931263069331474) (lf 7600869292068403839004) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279119897) (lf 1004411578487455764) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315693637) (lf 7748479264659274694668) (lf 7315693637) (lf 7315693637)) (lf 3522871)) (node (node (lf 846764701413228684) (lf 16107044928) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 581699) (lf 101161244287032) (lf 581699) (lf 581699)) (node (lf 7852679219) (lf 891794097328144404) (lf 7852679219) (lf 7852679219)) (lf 3506545))) (node (node (node (lf 13221666949) (lf 1134986279256260624) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 8043744298613848326220) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101173905) (lf 7453115184498247565320) (lf 15101173905) (lf 15101173905)) (node (lf 70926889492573) (lf 846774592655032370) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3154255887) (lf 1008906378532012056) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 122604674056200) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057693) (lf 9002893888271801679880) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 103361341620284) (lf 3293449) (lf 3293449))) (node (node (lf 14429642887) (lf 8265105201110486532124) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 105015708942372) (lf 138001394393267) (lf 138001394393267)) (node (lf 1108016365720617126) (lf 76972794019852) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3547567)) (node (node (lf 1564833) (lf 131955757547606) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442498) (lf 909834889686761540) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13724936103172250681444) (lf 846774590507466788) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 9150404794865009737744) (lf 13356032135) (lf 13356032135)) (node (lf 16040452267) (lf 9298122896727891165262) (lf 16040452267) (lf 16040452267)) (node (lf 16309248211) (lf 747672307484622856) (lf 16309248211) (lf 16309248211)) (node (lf 1056879) (lf 97863783481394) (lf 1056879) (lf 1056879))) (node (node (lf 9731956877) (lf 1135019264605519896) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 882810539720867852) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843297) (lf 6567707499954620760076) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 108858631225414) (lf 3293461) (lf 3293461))) (node (node (lf 3959644179) (lf 123156980039726) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 134153237332004) (lf 68723570860085) (lf 68723570860085)) (node (lf 110016824881924623630630988) (lf 765693307493105684) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3227987)) (node (node (lf 4362346521) (lf 8264961099116549947444) (lf 4362346521) (lf 4362346521)) (node (lf 50033081294923) (lf 909835982755938374) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104664461493) (lf 882808885621522468) (lf 139104664461493) (lf 139104664461493)) (lf 107214463729688)))) (node (node (node (node (lf 1106053) (lf 548928) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 8043699250522946633782) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336231399437) (lf 122609103372362) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528306077753) (lf 7231952430489609371686) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624270987) (lf 1008892084880637976) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 860264503768612872) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120967255) (lf 7305712368694143107080) (lf 8120967255) (lf 8120967255)) (node (lf 2105473) (lf 891813888269008952) (lf 2105473) (lf 2105473))) (node (node (lf 10134659219) (lf 10469507100) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 81370236092436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 6936804511016068513804) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 136351656640566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 860290894866645042) (lf 516155) (lf 516155)) (node (lf 62129856946281) (lf 7453331363877431509012) (lf 62129856946281) (lf 62129856946281)) (lf 3260771))) (node (node (node (lf 4630585349) (lf 1080977171206242382) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 963883575726948416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 134153237332072) (lf 13893198023) (lf 13893198023)) (node (lf 8255135803) (lf 846770195413827626) (lf 8255135803) (lf 8255135803))) (node (node (lf 112710479093899) (lf 819754091852234776) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325524299827) (lf 882780300131205128) (lf 64325524299827) (lf 64325524299827)) (node (lf 999919527894007962) (lf 7453331357280361742344) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17248952545) (lf 7453367414664683094076) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537312403) (lf 9150404801462079504412) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297269) (lf 105013293318164) (lf 136901614297269) (lf 136901614297269)) (node (lf 6778560549) (lf 9002857861673805905932) (lf 6778560549) (lf 6778560549)) (lf 3440955)) (node (node (lf 270359) (lf 117661435084876) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1098983324787834936) (lf 1630403) (lf 1630403)) (node (lf 8255332403) (lf 81370840530964) (lf 8255332403) (lf 8255332403)) (lf 3277173))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (node (lf 1053944579064422562) (lf 9298122895628379537484) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 123159128408208) (lf 9002641686692668473352) (lf 123159128408208) (lf 123159128408208)) (node (lf 68726792364093) (lf 882803389674061874) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892722831) (lf 1135009369000722456) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447603) (lf 105012488142856) (lf 103916265447603) (lf 103916265447603)) (node (lf 12839492374438441861148) (lf 9002902895471056437256) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3260685) (lf 891820485607211076) (lf 3260685) (lf 3260685))) (node (node (lf 1677910037) (lf 8265123215508996046876) (lf 1677910037) (lf 1677910037)) (node (lf 138001260109995) (lf 108864469516324) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925227) (lf 801722100888141844) (lf 1925227) (lf 1925227)) (lf 3293509)) (node (node (lf 1564827) (lf 136354072559706) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 945863680263340100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936101522781798452) (lf 97863514603556) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3506559))) (node (node (node (lf 1677795335) (lf 8265060158517142978576) (lf 1677795335) (lf 1677795335)) (node (lf 131403384971431) (lf 8855446074954330406990) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443400341) (lf 882780298319003656) (lf 16443400341) (lf 16443400341)) (node (lf 974959) (lf 7305757431078695960632) (lf 974959) (lf 974959))) (node (node (lf 88520417976457) (lf 1135020364117164056) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772796967) (lf 891789698409218060) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 666609717644263436) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 1098987168515063878) (lf 3375389) (lf 3375389))) (node (node (lf 12550643867) (lf 100067638165556) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 860290894061338662) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429788191944845590604) (lf 7305712375291212873748) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3391835)) (node (node (lf 6510092321) (lf 918833285130879028) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 108864469696582) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2023543) (lf 891820483057057828) (lf 2023543) (lf 2023543)) (lf 123158389325848)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 1116994970222854202) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468997) (lf 115455701016658) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905775554745) (lf 882796793409601574) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7453250302387237781643) (lf 12080021528) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 666607518017028104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120885273) (lf 801715507710803976) (lf 8120885273) (lf 8120885273)) (node (lf 8658067521) (lf 909828286778523704) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 860285395295158292) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 7748461250260765179916) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 103914386186381) (lf 113262180548666) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564855) (lf 105015306584114) (lf 1564855) (lf 1564855)) (node (lf 1657395039200723048) (lf 846758101054357524) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 1135024766928781398) (lf 2483200005) (lf 2483200005)) (node (lf 1515657) (lf 1008923970718318656) (lf 1515657) (lf 1515657)) (node (lf 13893165199) (lf 134148204101727) (lf 13893165199) (lf 13893165199)) (node (lf 16980598971) (lf 93465736970282) (lf 16980598971) (lf 16980598971))) (node (node (lf 702640716170477700) (lf 981883680853491736) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286629) (lf 909832137216704520) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555817037) (lf 846751503984590856) (lf 53332555817037) (lf 53332555817037)) (node (lf 3227907) (lf 9002893916859104002108) (lf 3227907) (lf 3227907))) (node (node (lf 810733704834072708) (lf 1008892084880932892) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 122605479460884) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 882782499758440460) (lf 7047274567) (lf 7047274567)) (lf 3277117)) (node (node (lf 221199) (lf 136353133035596) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 103360469106748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443662515) (lf 1098959680724336660) (lf 16443662515) (lf 16443662515)) (lf 3375481))) (node (node (node (lf 9597689991) (lf 113259361976336) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 9150593979034708475980) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 6936642379230459625480) (lf 1728595) (lf 1728595)) (node (lf 139105067245757) (lf 891810589734125618) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13892706439) (lf 123151745286168) (lf 13892706439) (lf 13892706439)) (node (lf 134702859460787) (lf 860268902083624972) (lf 134702859460787) (lf 134702859460787)) (node (lf 794719) (lf 9002920909869565952008) (lf 794719) (lf 794719)) (node (lf 3408145) (lf 945863680867319876) (lf 3408145) (lf 3408145))) (node (node (lf 3825410069) (lf 9298275991627431346204) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 111057050353700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943819) (lf 891794094777729044) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 1826967) (lf 138553498501216) (lf 1826967) (lf 1826967)) (node (lf 860231) (lf 107759119622212) (lf 860231) (lf 860231)) (node (lf 136905641320629) (lf 882806686598234148) (lf 136905641320629) (lf 136905641320629)) (lf 10939924496))) (node (node (node (lf 1138699) (lf 8265069165716397735952) (lf 1138699) (lf 1138699)) (node (lf 1974417) (lf 9150566962934502342742) (lf 1974417) (lf 1974417)) (node (lf 16376283284) (lf 74773770305544) (lf 16376283284) (lf 16376283284)) (node (lf 2105591) (lf 846777891995222072) (lf 2105591) (lf 2105591))) (node (node (lf 10805715085) (lf 1135024762163740696) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 945860934504169484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 828739301008506892) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 111057923014730) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 113261777895476) (lf 12550627467) (lf 12550627467)) (node (lf 11658900736126696718364) (lf 105014501277734) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7584210991) (lf 801722104780570644) (lf 7584210991) (lf 7584210991)) (lf 3178845)) (node (node (lf 123156108116112) (lf 9298077846437966217268) (lf 123156108116112) (lf 123156108116112)) (node (lf 120410282221707) (lf 108858631249990) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712130803) (lf 1098986069003108388) (lf 16712130803) (lf 16712130803)) (lf 10940022812)))) (node (node (node (node (lf 1204363) (lf 16107462768) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 9298276008120105762874) (lf 12282355879) (lf 12282355879)) (node (lf 13758980293) (lf 12818645084) (lf 13758980293) (lf 13758980293)) (node (lf 1153058410315284664) (lf 7231925411090868355114) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 42333143932933) (lf 13690830872) (lf 42333143932933) (lf 42333143932933)) (node (lf 8929061901273685835922) (lf 860278797419986952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 991257) (lf 7305739390291907379208) (lf 991257) (lf 991257)) (node (lf 8657969249) (lf 945857084065988664) (lf 8657969249) (lf 8657969249))) (node (node (lf 15944596496403) (lf 138548935098396) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023607) (lf 882810540257738772) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 9002839847275296391180) (lf 7852597349) (lf 7852597349)) (lf 3375413)) (node (node (lf 103914386137229) (lf 13690830912) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 105015306715186) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990771) (lf 882786896999645204) (lf 1990771) (lf 1990771)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 702640708586242064) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 1135043453861691456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214353) (lf 6789032397843495747592) (lf 13893214353) (lf 13893214353)) (node (lf 16846250171) (lf 7453313365971596410930) (lf 16846250171) (lf 16846250171))) (node (node (lf 918820095354028164) (lf 837769590141796376) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864357) (lf 945830694914506760) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398229021) (lf 7748515291257270468616) (lf 51133398229021) (lf 51133398229021)) (node (lf 3318163) (lf 909830485801779260) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 8265060165114212745244) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 105014500835364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 909804096717406220) (lf 16040911015) (lf 16040911015)) (lf 3440961)) (node (node (lf 86441664369572614215221262) (lf 136353267253326) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 1098983325056270396) (lf 1630279) (lf 1630279)) (node (lf 16846315699) (lf 882796790993436708) (lf 16846315699) (lf 16846315699)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 8043744299713359953998) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668770955282) (lf 666607517815701512) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153060609606975676) (lf 9002920932959310135346) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1224988445433233416) (lf 963882476215304216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 860278797688422412) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843423) (lf 74774039298056) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 107759388131396) (lf 3522833) (lf 3522833))) (node (node (lf 1269787) (lf 11677466670) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 12818645028) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772246187) (lf 1098959680723779604) (lf 15772246187) (lf 15772246187)) (lf 3408207)) (node (node (lf 2214830097) (lf 9150404811357684154414) (lf 2214830097) (lf 2214830097)) (node (lf 565257) (lf 122608700719172) (lf 565257) (lf 565257)) (node (lf 16712114405) (lf 101161244229668) (lf 16712114405) (lf 16712114405)) (lf 1116982327450206224))) (node (node (node (lf 2885804043) (lf 8265123208911926280208) (lf 2885804043) (lf 2885804043)) (node (lf 30240126951443) (lf 9298276023513268551766) (lf 30240126951443) (lf 30240126951443)) (node (lf 5839151175) (lf 747672311913824264) (lf 5839151175) (lf 5839151175)) (node (lf 2056439) (lf 7453367412465659838520) (lf 2056439) (lf 2056439))) (node (node (lf 1319057) (lf 1080987063388209176) (lf 1319057) (lf 1319057)) (node (lf 101717107957911) (lf 105012756545548) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 1098955282677268492) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 7248609372) (lf 3522847) (lf 3522847))) (node (node (lf 15944730714125) (lf 136351522422836) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905971869) (lf 1098983323579875366) (lf 139100905971869) (lf 139100905971869)) (node (lf 16175194319) (lf 7305739396888977145876) (lf 16175194319) (lf 16175194319)) (lf 3342685)) (node (node (lf 352291) (lf 8265105214304626065460) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 122608834936902) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880279) (lf 115455700910116) (lf 16577880279) (lf 16577880279)) (lf 11677491246))))) (node (node (node (node (node (lf 155655) (lf 12483584058) (lf 155655) (lf 155655)) (node (lf 1315079680977813508) (lf 1008906378532094006) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1679437) (lf 111057654505546) (lf 1679437) (lf 1679437)) (node (lf 9150697582724241866934) (lf 134148204101668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476770955) (lf 85766202163224) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 107764958093380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553853078) (lf 765686710691774472) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023647) (lf 9002893914660080746552) (lf 2023647) (lf 2023647))) (node (node (lf 5570207763) (lf 98966515908636) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418967) (lf 1098983321835044876) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925351) (lf 6936777489418304241676) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 51131384569869) (lf 113261912113206) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150149788) (lf 105014769811498) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040714415) (lf 9002839851673342902292) (lf 16040714415) (lf 16040714415)) (lf 3514795))) (node (node (node (lf 872488965) (lf 963877534721294388) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 1080976068271767616) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 12818677864) (lf 1695823) (lf 1695823)) (node (lf 8389615707) (lf 828755797172748330) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887797112474236461060) (lf 16107044888) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64325255864371) (lf 828737104602660872) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 9002839845076273135624) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050849) (lf 1098979471933636664) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182836929063844724740) (lf 7896017197248293535772) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 909832138022010900) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693605) (lf 846753701934104588) (lf 7315693605) (lf 7315693605)) (lf 3277113)) (node (node (lf 846763051944411276) (lf 16643981376) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 105015709335608) (lf 614467) (lf 614467)) (node (lf 7986896979) (lf 9002902902068126203924) (lf 7986896979) (lf 7986896979)) (lf 3539313))) (node (node (node (lf 882786900221427845) (lf 85771570872336) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129204361715851) (lf 8265105227498765598796) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174915729) (lf 630578720796672008) (lf 16174915729) (lf 16174915729)) (node (lf 68727329366109) (lf 846774593460338738) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301739535) (lf 1116992771199516696) (lf 5301739535) (lf 5301739535)) (node (lf 64324987297813) (lf 105012488110088) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718491165) (lf 891787499184635912) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178765) (lf 1098981670956892220) (lf 3178765) (lf 3178765))) (node (node (lf 14429905047) (lf 8855401011470265925660) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 105015977410596) (lf 103916399583387) (lf 103916399583387)) (node (lf 8121032807) (lf 76973062455308) (lf 8121032807) (lf 8121032807)) (lf 3178821)) (node (node (lf 1826977) (lf 136353804124246) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 909834883244310596) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 112434676557187077582389300) (lf 882803388063301668) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 918813493921579024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 8265123242996786741326) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 801715503818375176) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056863) (lf 1098976173398753330) (lf 1056863) (lf 1056863))) (node (node (lf 9731956877) (lf 963883575726948376) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675319574676) (lf 882782499154460684) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12987084341976450695200) (lf 6789068428839538032652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326229) (lf 108858899660870) (lf 3326229) (lf 3326229))) (node (node (lf 6107389979) (lf 131953073193006) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 134148203995172) (lf 68723570860061) (lf 68723570860061)) (node (lf 13429788193594314408036) (lf 6789203541226405904404) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277139)) (node (node (lf 6509830169) (lf 9150404814656219037748) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385855918146) (lf 1004413780866187334) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980549813) (lf 103360267517988) (lf 16980549813) (lf 16980549813)) (lf 117658683621400)))) (node (node (node (node (lf 1138821) (lf 1597504) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 8265069186607118663734) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625469003) (lf 1098989367538212938) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121131065) (lf 828753597075750950) (lf 8121131065) (lf 8121131065))) (node (node (lf 11476885643) (lf 1116978477548142616) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 630578720997998600) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510272537) (lf 7453286321284087955464) (lf 6510272537) (lf 6510272537)) (node (lf 8658067577) (lf 891813888537444408) (lf 8658067577) (lf 8658067577))) (node (node (lf 10403094675) (lf 112160655638556) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 860278798225293332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 7231952416195958210572) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 85837127663781805736230924) (lf 138550679928886) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 882810542271004722) (lf 516151) (lf 516151)) (node (lf 70926084186217) (lf 7748479269057321205780) (lf 70926084186217) (lf 70926084186217)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 981902379597906006) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 981897974504865856) (lf 1515687) (lf 1515687)) (node (lf 16040714443) (lf 134148204068959) (lf 16040714443) (lf 16040714443)) (node (lf 16980599027) (lf 882798992432857130) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321394720901) (lf 98960341893144) (lf 86321394720901) (lf 86321394720901)) (node (lf 29140480991253) (lf 1004410478170505224) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126021967331868826) (lf 7748479262460251439112) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162371) (lf 882808887232200764) (lf 3162371) (lf 3162371))) (node (node (lf 10537312389) (lf 9297978754052024352796) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 81370236551188) (lf 16711622839) (lf 16711622839)) (node (lf 16443547845) (lf 7305793435686459179020) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 270351) (lf 119860458373196) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 882810542942093372) (lf 1663171) (lf 1663171)) (node (lf 7718199347) (lf 81371108966420) (lf 7718199347) (lf 7718199347)) (lf 3309941))) (node (node (node (lf 2617368583) (lf 100065222246416) (lf 2617368583) (lf 2617368583)) (node (lf 1053937981793255562) (lf 8265123241897275113548) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131955221430416) (lf 666607514057605128) (lf 131955221430416) (lf 131955221430416)) (node (lf 114852675792889672658419772) (lf 882803390479368242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745222795) (lf 112155286831128) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 74774039224328) (lf 101716973740181) (lf 101716973740181)) (node (lf 105181121531399715726917660) (lf 909801897694150664) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3293453) (lf 909834883042984004) (lf 3293453) (lf 3293453))) (node (node (lf 31338296188949) (lf 9298140883638609985564) (lf 31338296188949) (lf 31338296188949)) (node (lf 138001260109979) (lf 108858027065380) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315742795) (lf 828743699055018004) (lf 7315742795) (lf 7315742795)) (lf 3342661)) (node (node (lf 1826971) (lf 138553095848026) (lf 1826971) (lf 1826971)) (node (lf 581701) (lf 107764958068804) (lf 581701) (lf 581701)) (node (lf 13724936103172250566708) (lf 97863783039012) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3539327))) (node (node (node (lf 1677860873) (lf 9150503874056812068880) (lf 1677860873) (lf 1677860873)) (node (lf 8781505959233624260750) (lf 9150593980134220103758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443285653) (lf 891787497707962376) (lf 16443285653) (lf 16443285653)) (node (lf 909407) (lf 7453331383668640809016) (lf 909407) (lf 909407))) (node (node (lf 9731940489) (lf 981902372551442456) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 1004411577950584844) (lf 30239992635415) (lf 30239992635415)) (node (lf 942181) (lf 666609717912698892) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 945866979402203210) (lf 3391773) (lf 3391773))) (node (node (lf 14698127515) (lf 102266661453876) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 882810541465698342) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429788193594314358860) (lf 7453286327881157722132) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3440987)) (node (node (lf 10805813393) (lf 1008905279020466228) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 108858027245638) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147479) (lf 107758314094628) (lf 8121147479) (lf 8121147479)) (lf 131952334995480)))) (node (node (node (node (lf 1138823) (lf 14631067738) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109418018) (lf 7896134307331279798330) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132458639373) (lf 122609640210514) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303956283577) (lf 91266713714726) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1155085) (lf 12214255640) (lf 1155085) (lf 1155085)) (node (lf 8929061901273753084066) (lf 1004384089891045384) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 991329) (lf 9002812823478508863496) (lf 991329) (lf 991329)) (node (lf 8658034801) (lf 909828287046959160) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 801722103908155412) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990819) (lf 828739303424589836) (lf 1990819) (lf 1990819)) (lf 3506479)) (node (node (lf 88521223348365) (lf 131953878499386) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 97862910967858) (lf 1564847) (lf 1564847)) (node (lf 1657395039200706664) (lf 9002857866071852417044) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244397))) (node (node (node (lf 4630683653) (lf 1008926176385433690) (lf 4630683653) (lf 4630683653)) (node (lf 12349390984) (lf 1008926169741606976) (lf 12349390984) (lf 12349390984)) (node (lf 8781650092016033906830) (lf 5460866824533992112136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315739) (lf 1098971775352242218) (lf 16846315739) (lf 16846315739))) (node (node (lf 7526974222789667537028) (lf 1008905279020367896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538930286613) (lf 909801897895477256) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 9002857859474782650376) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260675) (lf 891816086486958140) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1116978477548437532) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 105013293449236) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 882782500026875916) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 188431) (lf 138552156323916) (lf 188431) (lf 188431)) (node (lf 15369609413) (lf 103361072848956) (lf 15369609413) (lf 15369609413)) (node (lf 16577880275) (lf 1098959680724369428) (lf 16577880275) (lf 16577880275)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 9298167931624653324364) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668972421186) (lf 7231790284410349322248) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141304224719037) (lf 9002902918560800620594) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13892968591) (lf 131948912050200) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573461) (lf 666609717040283660) (lf 134702322573461) (lf 134702322573461)) (node (lf 778331) (lf 74773770764296) (lf 778331) (lf 778331)) (node (lf 3440913) (lf 107759119597636) (lf 3440913) (lf 3440913))) (node (node (lf 3825475609) (lf 98967723868206) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 115461539381284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040943787) (lf 81370034765844) (lf 16040943787) (lf 16040943787)) (lf 3260747)) (node (node (lf 8191210140627507527822) (lf 136355548954736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581641) (lf 122608700686404) (lf 581641) (lf 581641)) (node (lf 16980549875) (lf 891813885987192868) (lf 16980549875) (lf 16980549875)) (lf 89619861864464))) (node (node (node (lf 1006739467) (lf 8043744265628499492880) (lf 1006739467) (lf 1006739467)) (node (lf 16107552912) (lf 8855446079352376918102) (lf 16107552912) (lf 16107552912)) (node (lf 134154513055892) (lf 74774038741000) (lf 134154513055892) (lf 134154513055892)) (node (lf 2105583) (lf 846777892263657528) (lf 2105583) (lf 2105583))) (node (node (lf 1187981) (lf 1008926169741606936) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 945832893937762316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 846753699786424332) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 1098989367538286666) (lf 3408159) (lf 3408159))) (node (node (lf 14698111115) (lf 117659824472116) (lf 14698111115) (lf 14698111115)) (node (lf 103916399665309) (lf 105014501376038) (lf 103916399665309) (lf 103916399665309)) (node (lf 7449731119) (lf 9002812830075578630164) (lf 7449731119) (lf 7449731119)) (lf 3244381)) (node (node (lf 1335331) (lf 7896134304032744914996) (lf 1335331) (lf 1335331)) (node (lf 129206375243915) (lf 122608834904134) (lf 129206375243915) (lf 129206375243915)) (node (lf 16712130791) (lf 108858631045156) (lf 16712130791) (lf 16712130791)) (lf 10469531676)))) (node (node (node (node (lf 1335435) (lf 16644333688) (lf 1335435) (lf 1335435)) (node (lf 11745419399) (lf 927853678659469376) (lf 11745419399) (lf 11745419399)) (node (lf 13758980237) (lf 6980100188) (lf 13758980237) (lf 13758980237)) (node (lf 136905708437688) (lf 9002812842170206535722) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 81000833945388945089052676) (lf 13825064984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 860280996443275272) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 7453313342881852227592) (lf 1794139) (lf 1794139)) (node (lf 8657969217) (lf 101162049830968) (lf 8657969217) (lf 8657969217))) (node (node (lf 29139004497941) (lf 6715425576528734748700) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 882786897200971796) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258181) (lf 7231970430594467725324) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 6936696433977169445004) (lf 13825065024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601568) (lf 1098983324385181746) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986913395) (lf 882786897804951572) (lf 7986913395) (lf 7986913395)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 9663873040) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 7896134317226884448332) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16175079631) (lf 6936606350433440595976) (lf 16175079631) (lf 16175079631)) (node (lf 16846119099) (lf 828760194950823986) (lf 16846119099) (lf 16846119099))) (node (node (lf 918820095555379332) (lf 100059853537304) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325255864341) (lf 1004418174752014344) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605853) (lf 882780299929878536) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 909830486070214716) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 9298077833243826683932) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 105014769303588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 909804097522712588) (lf 16577781959) (lf 16577781959)) (lf 3473729)) (node (node (lf 1319067) (lf 138552290541646) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 891820491177246788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16309182643) (lf 91266444738596) (lf 16309182643) (lf 16309182643)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 136349106503696) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 8265105228598277226574) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698602707) (lf 666607518621007880) (lf 14698602707) (lf 14698602707)) (node (lf 140754468946108) (lf 97863514947634) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1224996691971784716) (lf 981896874993221656) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702859460757) (lf 860285394758287372) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827035) (lf 1098953083654569992) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 1098986069003403332) (lf 3178773) (lf 3178773))) (node (node (lf 1946378251) (lf 112161863598126) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026781) (lf 6980100132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1126030764498567338) (lf 7231871355800711905300) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490127)) (node (node (lf 4362346525) (lf 8265123225404600696878) (lf 4362346525) (lf 4362346525)) (node (lf 7046995977) (lf 1098986074036666436) (lf 7046995977) (lf 7046995977)) (node (lf 136905641205941) (lf 101162049536036) (lf 136905641205941) (lf 136905641205941)) (lf 1335320))) (node (node (node (lf 2885902347) (lf 10469212184) (lf 2885902347) (lf 2885902347)) (node (lf 32439150206995) (lf 8855446081551400173658) (lf 32439150206995) (lf 32439150206995)) (node (lf 118211661586583) (lf 6936741458422261956616) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056431) (lf 7748515317645549535288) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 1117015860944044056) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 76972794044428) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 6789149493632830849036) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 134148204068956) (lf 3178789) (lf 3178789))) (node (node (lf 18143888187405) (lf 138550545711156) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916332548252) (lf 1098969576328912934) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040943823) (lf 7453313349478921994260) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 417827) (lf 9298122882434240004148) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 1098987168514957382) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880247) (lf 6980075556) (lf 16577880247) (lf 16577880247)) (lf 12080930868))))))
set_option maxRecDepth 524288 in
private def p25423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e263c484fa8dfb1e4427d46fb8f1e13ea0dec6fb03791be637c81bc8deb1bf40de46bf8dea06f2005c6bf00151aee35d800a8d6f1adc00546b58d6a002a358c6b100151abe357800a9edf07e42918f6e867b0e3419e433f871a0cfa253c4d7094d10ae26d842a87d30e9c1f443ed874e0fb21f3c3a707cd11761d4845c8af70e4c2bd4f3389be3cca7dbc2031f7d3e063508f808457154c7db40d381a608aa7c7c3af1f1d3e461d78f909f2716fc7c94f85875e3e127a2c3a31e893d7e2938f5e9f9707c42754f6580b63d927bfc38d1efd3dde1d58f769e6b0eac79a446589be1192137c39704dd10de27184368497080c125424f8406093a126c20304990eee1d583ba8957137c2554405875e10121ffc3af07fd0ff61d783fc9e2b081478a430b872a0c2a187c395061d0c461ca831086b30e4c1ac435387260d4a1a8c39306a108b6100822c84a3080c1284295840a0a5214cc2050531119e1d8846687970eb41e5448989c21222243c4e1090d1216270848486130e54184430d872a0c3214ec20505390a5e10282968537081414d42538406094a1e6c3ad07990f261d683c8878b0eb41e243c7875a0f1a200c3af0801100e1d7840289031384240448389c2120a259c4df096512be26f84ae895b137c25644b189be12c2787c3af1e1d3d361d68fca9a6f080c69b4f3f89c23cfa0d4c20503511ede1ca8f4c8dd31edc3744fd188d6376a37bc6f703793f3e28485ea8e471edc3914fcd8dca1eba7e5c0650a860f327e4c0d3019e008a7e3c6330cb93f160ef835f02c2062a2bdc63506a515e62bd85790a313f0e7e18fc5030a061c61b4fc598ba06046234fc398aa30fc0c18cb09f8319d433e86589f7f0ebc2ae85189ef70104796435587260d522a0c5410a7a1a2a142c1ff05093d8e2a881fd1ec53c9e3528f7a8d8b1dfc36247158b2a3c9c38a4fbd818a097a1abc39306ad35061c9863506ad34f60b681a49a6f157404982509a671a3c2e186509a6316142c0851893e307f403c824091b323644f88d330816351a4f8c8d913e2102469b49f1881e23624f3c42f080923666a08d3d082a34c2457c8d9115e27c44f0832713cd27c618d831f13e122be46c88b9115a0c744574fbb8cfa19cc31045b1872616c42da83589db310442068ed89f7300cc1da4fb783fa020412043b58a4a0ed23a6c77f0e993ed60838035058e3d047d9cf39024d1b963bf86e48dcf1cdc3734fb1882a105c625422b8d0619fc115826e9f5f15d41c880c504b93eb634a839c8d3b135434e84e69f57148c0158f709f53148c324856c9f4f149c2a881fd00f23d7c11f8fa59e461bfa7d1c0bf0d461a2a7d0c3ad09c613841e64f9f82b2054c6bd4f9d82a6049a7cdc081047d1c663dc87189f3326c42b189d49f2f14ac2938ee09f2b37cc2918df49f27046423342f5871e0bd27c0c38b1f013e4604483fe9f1f05bc0b583fe9f1b138478e802302d2075a7c5c7c90e291bbe3e086ee817f18c43178518817702ec00780be9f1318cc32f4f8782c612a27c2c0890805119631b8465095d3e0e26a81ed1f02139c3a087858f0e1e127c0c1ed07413dfe316816706793df61c9863d1ef715e434544eb89ba13aa7bcc4df072618fc3454f77808a0eea7bac5d90cb906a62df81190531069e0d381bf03513d8e27d8f630ad93dce159810502510836290820c8f771c04360c7bb0d813dc60fc8f6f8586083a311c0f70171187e31186750c3d3db635286589ed715ac7b4c7970e053d9e323841b0ad93d9628184fd07913d8e3ca87b90f113d8632385cc9ebf07e4018820e9ebb153c2b44f5780763d5a7adc3a307693d662a885689eaf03c405c4f558e921e5e3d9879681db066c07680b49ea70b0c7a8c6490b991af63a686bd1e9f1c1c10546b98d721eb42e64f4d8c0a051c18647538ea61ee43a34f4b830602927a4c7530f721bfa7a3c0f100e53d16294803707693d0e08381289e8314ac163820e9e7f18140a384849e7b0ea42d1810708b93cee0948f398e0a1b8e3ce86e29e6f1d4c3dc86c69e6b010c1dd4f338c6612ba796c087016915be1d78f2c8ad715bc276856a9e63043c09a4f2f8a9e103c2b64f2d8aba024c2004f2b810e09841274f21826a007408780f30169043e087810d03ad198e2718587086d198633086730cc53c4e10282d71e251d463bf87508e1f3c843874f298ce216543e38f278f921e7a792c7b90ea53c8e3dc870e8f2719342b647678d721d9a359c6b30f253c863dc87949e3f1a442ca470d8f761c32385c7b90e151c463d987108f071e0c36cc7a30db13c760a0814500453c6e0a1813f00453c66319816f095d3c5e06280e0873f0e2c1cf4f15859e044414c48d99e2a23641928319117d236678a8a09062e236278ac323062a0c844634f13822216d414c4f11838207240d24a5591c629542478a4a9e1f05ac0b784029e1b3c3474b84191cf93c36209840d1d093ab620c8eac9e0f070c0e581a49e0b3c1469584171d853c1620c84151a4d082e0fc820a9c87390c7838f049e17341c67b82b11a593c1e7838deb0546392a721ce4305720a8415a8dd09e1319ec339816d06a93c1e15382bd1b893c167828e439c860ab41618dc29c87378c1548e429e0b374c71c82b11cf13c0e7818f05004e00ac6714f059e06313c0188c369e0700a401780351871) (q (ReplayFast.packedGroup 6 0x101c8638b710942419c26550c7967a424414f842115ba43167af8b7aa17704a42e686412175430e30585caa16305ec85850c186ce264285fc7050f3a171a85ec0fb00e542ee0bd8393215f06141c28b6c96d316948578b68a173041c0828b7316d242de1c98395216b04642df829ca16700fc1dd50b18c820e12857c393072a16742d1829d02322dca35cc20f0d721c12856c7970acd427e84f80a0a1570e4c1cb909c931b269c18d898ca15306741bf50a78b6a0a5a80dd01b0149429603c80a4a1470cdc850c55113e1427e3658702a123424454e83e116ed4276043824aa12308d4848509b824e3ce41065099806a049c84bcf39041d42562d7810b08b5424e0aa8126a1230e545b588af211f19ec3448620a11b083c2e585f38f3a1c1209ec361027a17cc13d831505ea1efc845c71f0e7140462de9010a11300d410350878a5e3cd2842c5d70bc634c2809c0cb2025420e05881ef03491eee3dd820ea10305e431f84aea0ff1a8c2ec861ca0fb1aac30e4fbf8d563f2a0afcfbf0741026604c815f031941ee0b090798c520cf283bc603062141d635584eaa0e707ac7c64a7d8936123c53e428b9e36008c145830ca0e315cc2c946f18f421bc27cccf9913a141be18f81390be20bda836d06d1d4a183c780506d8c1618447544a7994f223fc24888f094f3124c24e8a78a0d7274c24e88a4a0d3126424b888e922b24544e784b91239245625b84c51229419e24b848b14ea12dc53e48f3893223ca244c14709113bce25b889091e7125c24588f29d9f23643e58ecf08323bca832c49b14a9418e2b189da929f130426184b5129d41864558563114d417e22f8480a0bb12fc1f6419f82da0ddc0cf505b83ca0dac34a8321073941661c9816d03ad415e0b68356a0ab240c25b88f8a0a7087413750518332043a827c29f207e390a810c33f0e561cea7dcc37b20411be60f68fb881bf1be406f504d807602d2825c45f09093e0e0ee8f8303114116822817305294126025821aa08b06a48228296a08f156c12850458b7a12ba821c03d00e505a60b4812d0341410613d8f7ea07f044414a4781828e121a1c7c781071d40f633e84aea0770ec41d784aca07306dc070503780e640d600c8134a06701a407050319f360382817c041016940b6368874e8d6b1d5435a502b807a3d4c011500b88de19827f2c24f049615747f24429a01610a2814c39f031a409e37987409f1b031c06f40af815e3e32812c16902d6008a811c16f03491be636c86f88ebb1db43ae502182da350280fc46f0849407633a867d0cbd406e368879aa0331a9c80650178bfa1a2a80ac3e5202715dc21450118b721a2a807c57704b9403631a865e9fc70db47f1500b9f36037a804c68504dd401e349838e9fe70db47f9500582c218a419f50038f5a1cea7f0c6331fc1400635384ea9fff01bc0704f6183da3d827f3c5750d3e3f9a0dac1b51fd13ff610787090e9d3ebe7d78ffb9f161b4a7fcc62d07ca12a27fbcf1b061d3fd6065842a9fe7077c2628f609fe318fc2594fef818e10ac1ec85949fdb03147f44feb808202da7f4c39f1f7e037a7f3cfd50f873e742c946538ac61a4426381630c4e0f9432987c309513f960bc84b08def1bbc37b46699f161ca4334825c9fc71a541cf4fe182de12c27efc57308513f762a183ca8f871cdc3e14fdb8a4e3f667af8fd79ed215b22cbc1790c7e12c22c8c5970cca16427eac1df1fa71a7c1cf46698cd20cfa7dfc6db0e813ef6270845f1e313ee6350839e9ec31a847b04fb58f4216527d6c08901793e763a187a68dd71bac3a046dd8dba03827cdc75b0da53e1e2bb825e9f07038c36c86f09eeb1d9c3a54f738c4e129a3c0c7ad0f013d867b0839e9ecf0e747b0c7410f0a0e3a7a9c05500ae075a3c7c1bd0f1d1b7636e87a68f47189c3d14f41818e0382795c1191e4f16fc14d4f2180823c824f3c3af13cd3c5e0148f9c9db3148c7b047cf8a563d4a3e6c5231ecd0e2e1c58f828f97104c76c47c988323ee23e3c6311e4d1f061c88fbc8f7f0e2c7d647b983f23ed21dac3a307691ece2a98f9a8f47135c7c34787806a3d02106c1f9041903b601d80ec8eff00dc7b947718d463dd23a2c2031e55081e0fc820687430e2c1d0425d87220972120c1fd048108fe0fe823e89cf07a478b438f89aa139a17bc38f05ed086e0fd821a842f07ec10b421983f6086212fc39104bd096e1c8825a87d70e9c1f542f9871e0be2179c38f05e508260fc8208847b07f411e420f83f2083a143c1ff050d0e761c5839c87370e2c1cd439987160e6222dc3a908b50efe1d283be88af0ea422b445987521162254c4d7095110a626d84288deb1d1437a47438e8a1d0a398c7450e611c963a287248dbb1d1436e41bd8f0e06f2379c7870de51d7e3c3875e8e6f1e1c3b846db8f0e1b6a375c7870dd5002e39b800a8e131cdc38446d18e6e1b4235dc77f0d751dee3bf877a8d9f1dfc36747698efe1da23d0c7a30f411eb63e087be8edb1f043b6472b8f821caa3c6c7c90f191afe3e486be8eb71f243ad47298f921ca238fc7c90e3d1e763ce87ac8ef31e743bc47358f3a1cd2393c79d0e4d1dde3d987768eab1ecc3aa46cb8f661b2a3c4c7b90f111abe3dc86ae8ec71ee43b146718f9e19c23c8c7cb0ce11e3e3e686708f1b1f1c33844fb8f1a13ea3c5c78b09f5) (ReplayFast.packedGroup 6 0x18345a490d98a4a2d8a609c129030a2d62306c60d0a5a2eb62938bd88d8b1c1c3728129030a2f3a306c60d21b243ec36290b71662304c5d6803921f12eb685b8c13020e00e41c98395185a16d487e829d174e2eb40088019041e1c1c372812702a201cc56351058022007405c5103807601cc880c017017143fe20380baa17300ec85c40b78022007405b4bad87260e5414f82bb052e16d45d650f79eb63d542b44b2d8b6a0b5414b4af5966e105459646c5a1b21b1407b8ad48d8b2bd487d90d90c1a2bf423b86e10072036c15d820f0e0e1b1487b874d0dca43fc7ad4c1b81fe306a87fc407057600e407790b707260e5455d8ad1020e16d4094829d02f62fb223bc5c1216e11da57ad0fb0072436485b80f715ea2b5457090f921fa2c1a87cc2c721f143f61c983950b6a0b4414b50fb8c1a2f4a87cc20f0b46041c37f87070e0a1d8c372879d08b6049c24a85caa1ef012c0a88070a1eb0b1c86d50d98c1a43645e950f1842a08ec3c450d9872a0e4c81f829f00724364857d0af0f6143661ca8393207e0b4c86f8f13185a2ee42ce87cf184d43561c9839721b13d1e10882368c1b0f6c3064bf98022006485e4bed8022007407b80b6970f03c45684b69852e16d423b460d84f20e4c1ca860d053e40fc86d82c71639183685b8bcb07521b8429b81fb07260e541cb860d052a40fc14b801d163a1674287803504a608345c086ff0f1215445ec460d84122b941cb87050e021e743598b69155618342c58b868c1b2f64370853707260e542a5860d17be16d414e801917c700ec7a34b8781de09da5b4cbd90dc214dc03487010d661c143ce8ae516d2152c2c58b7781ee43525b4c6e1042218345ef82d1046d183685b8bcb0c1a168c5d182cd0f9e2eba575c5510f992ac625083ec953b082438acf690ad11b865bb8ab108462fe45588b8721e21c542908b77080e1b845b4841d041643d437f87070e062bac5f18bed1e4a1b3c3cb8a9ca1eb1b841188bf9170e43c438a8521041643dc87a8a8ca1ef0f6438a50f58e061e5c38386cf0dfe3c945bb8ab1083a2e1c87887150a42101c5608ab5153b3cbc2a78a9ca1ab0e5c13b4bf98e2a1b845b48bf904620f645664b878dc208c4878802b006200e45bb8aab08462a3238ac6e104622b1c38a90d517a51c5638a842316ed1c566138afd21e22b1c0158b77080e149c8798715180a01ec5c386ff0e0e1c0c79286cf0f2e0fb4052856d097e30725c3d0f10a4e00ac1054715a1e643c457e8527158e00ac5bb8407219e2e1c10580790dfe1c1c3818f230d9e1e5c11f80a10ad215b42ba86910e2a1f02879c5510a9e2e1c8678c04a1e32d743708b69169a08c41ec8a988e271c4c36790a4a1ab1b845b483df21a9417601a905d152543be3268adc909f0c6c4274c1b820e0e4c1ca90b7053a16d460d50ed820a041c5a190b716ad43ae03c807b1702433c5e250e9857a083a873c31f064e260a872d0e50a42147c5a450e597a614b45ae4b7796ee2ac655886e0a1c71acc2a550e182161aba86fc393072a044414e50dd8a1e17aa86dc393072a2f7c8538b8ea1af0b545d74ab195622f4c11890d7158d43660438252a1af2da486ac3d317e5434e03c80a09563434c558823115552ac65b4823107a22ac2869cb6907b20f7c5df50d1882a2d62867c393072e2e4e2ae809304a52dde3708b77072e0e5427e822d00b22e4a866c5f31db12e4e5b48b92a19715443c450c98b4a0ac430585cb0be608325c9cb9307ae0f845f94b9395620f545634b778dc22da40e986891726121c7bb8f35077600fc5588a9316ee2a3246eca55148e419446e50c7855e08322a9c55307d52e4e5c986e0a0bb00ac0148b0a97272da41c98395072e3ddc1dd800d002200941168509053a0f5c5f98b21169a2e4c0a9905c94ab11ec52a848d092a2382862c507080142ee08282b316e23f3478b509b893629ca5b8c51d05662dc2848c48f15012dde5bb8155045e2a925bbc09716ee2b1c0e2867b039a1a2484d8abb08d2068456886192121426e0e281cd08fa068444450918c16223a82ec105055e426a5bec42701b6162c2274b7783062b025b8c5a521852dbe2958c2c96db1aec3834b69872a0e5c59ec54300ca08b2587c3fd07fe141c00b822c95bb149c1078f691e5d2a7603d905d01491b865bb8b3d0a422a74382879d16e22dbc3708b0f21220a7c2378b7d16d2430a54ecb3d153a2b74848829f21892a7607b86e1161e2dc45b7842308de2df45b48b3d16ee1484848829f0c16172c3d88709008a2db40158a9d026242e60398b75802e02da5b6cb3d0a422db25b8cb7516e22cf401c852d21220a7c7fecffd1eb542be384820ea0cf01ec38386cf014915be216856e96f7016c1e54b738102154c1f64b6b80f60292370cb75167a00d4848829f0dc22df4295820f0dc22df45b48b3d0a5642e401a9091053e1c1c38286e50f3a42ea370d0b9167a00d4848829f0dc22a745b987070dca04a4093818502a22daa5b9cb3d006a2dcc59e852716f52dce59e8b6da1220a7c1074b6b96da0b6c5b546e1967a00d4848829f0dc22dbc2968b730e0e083a5b9cb3d0a5a00d43a68f5b16e310545bd46e1a122074c3418393039a1a2429785e10bce11a45b984af090a1b840bd90ae8dc300fc85c8b3d006a424414f81290dc21b8c3bb87050776))) (q (ReplayFast.packedGroup 6 0xaec1518b3517363c4c236830f1e9a305c7dac47d17ed3e16065900e9f07138426f8a45096e29327a7c6810cf219627a2c411030624e279dc2bd16c13bce01c8b60983730ac20d8c2098272e541d04bad8d3e0e6a5cec4e111412e567da873e9717400c32848f189ba13842488497093a23c25c3c3b11f252df602d83c696d31a9c7e541b5898e026c0ee869106da06d48144b598c7e05e41ab48cb86da0d9c4654b578a9e2d4e29290f68b5b16b43148286968701947ee4b3f91163bcc4464b3b8d52188259bc51d21852c9e0c18c728ed31b943b48127092a116a590c05304312ac603d841115611cae395833c96332c6415882b3189d2c6662882c718cd2c5637f820a962313dc22e4b0b8d9e3d3a583c50f04a12be61a08d3695eb3cec7af4ae39e8611743b186de95c314841054adf8582060456ccf3b041d2b562ae8402954b153c20988bf15162df42b44a8b80f6104c05049e5866a0a724eec537009608624a8c341053522fe03d854f117d0fae2a783ea8e1b14dc82446b18e1a1ac245fc41307d5122630284888d8b13fc27e842d0792159e00b840082af00c40158c4082973dd47ad407d82ae11dc36280390a5a01f40a58adf15aa2b8c1578105041e1c1c3728af90251052e45f814b05520abc58c414b917e14b401c814b1632083c08287070dca1d340948f5b02f6101c1ee85671551052e01c852d041e1c1c3a68f5b080e1b9445f8af5020a04a40bd818507ba2b6204cc49d12a101f6362815708ee01f404c8b0b05ca14b401c86f70e0e1b943a68f5b0d060e4c33d8af50cb20e0c0bd8129020a2e5420a8b9c813314b401c809913ba14b401c86f70e0e1d347ad8af500721bdc38386e50726052c5c589e502f618341bf49e582aa04aa37bc52d0072083a0a5c1050a5a00e437087070dca1d3409481271eb61bdc176814a8def101c0bd83dd0ace2a920a5c67b038a0e54275849d093228442f089e481332b7c56a8ae1020a0abc10787070dca424a03ec1570d8a14b401c847700fa2b7c56a8105055e02645839097168502662d282af020a2d4a03ec1570d8a11dc855852d00720e8c37081fb03a61a245ab8b0b00fa2c545888b37167615442d2820f0dfe1c1c3c4874d0a6614e47ad8b21080e102c5938089085a0ffc82583c480fb2d5c58590ab06b614b401c83a30dc207ec1c48b69020a2d645c48a8b1866083c37f87070dca1d3409481271eb605ec0ed8407082a2cfc025814b0d5e01f403f86f701312d660828b5896d314b401c86e103f62e745cf87870e0e1d347ad841517292c2e5858b15058e2e7a5abcb5713bb277459b82af17392776296803913ba231a5b1c7091411277657a82af13b92d5e2968039041e1c1c372874d1eb62bd45a1810513ba2e725a1c2db07260e54094817b16c51b160ab84770dc20e4c1ca8b8f163a00d4157810516ae0bb45d186c5175a083c38386e5025205ec5a18bdf05b62d8e1c185d906652d0e01a8477171e0414157820f0b4a2d0a5acc5a516a51b165c78b1d055e00d45ac8baf171e2c7408282af006a1b125abc2af006a2d5c5d78207020a1b125abc035055e04145ab8bdf072a2eb410787070dca049c0aa896d05b62e8a5accbad041d2d5e29585a5041e0a1438c86fe96a700d42958b43041d2d360ef9028968b03dc05d4b4387261c1c38286e50f3a04a485885cc967f2b445c390b896170ac41578b3a95b3159c56046fd82161bf2504c52d0072082a4eec52d00722e5420a88c78d7a3d6a37ec5af08b9094e205854f0ad9085637081fb07260e5c10a82130dfa1abc2a6807504a50ca61768328917f0f6c5cc48bd80120a1a456c36112e1055e23b8b4902ae2d145a4823516ba0f7c54c48658f3a1e62420c74307411eae34d83a08e370db44cd46fb882a0ed2005c1fb00fa013c0054157a1b22d0c3d58ad91616210437d86e105da0c4c33d81c5072a1a2438d8b650c3a13ac307815902ae22bc5048a1115320b8c350835b072a28241cb89dd15b203c47f688648e371b84176846d16ae16bc08582850e361da4249845a90830e4c14f82a121522d1a37dcb0b0dc20bb4189867b072a1a2437d810b16ae11b45b2861d0c1e231a37dcb0b0dc20bb456c80f7167e1bec5ab802d0b5e0a1438d876908ba0e544568393072a04c445e88bf1082220c0b3835f1f051bee37082ed167e2d5c2d782850e361d3437d4b3f8dc20bb42368b650b4a0a1438c87a90c1e172a3d5cb43020a00dc1528155024e1b8c3a586fb9eb643445b1460d8bce0e122b3c0f1217111de1c983950c1a43e45a48ad916d20a7c23b8b6505ae16d416a8b0b053a306c008801d16162d1c2b384070c45159e01b8f5b0e9e1b9c60944778c1a2d2487c8ad916d2159c86f84768acf2d8c28790d5167e42dc5ab85a3053e0e8c37081fb0aa22d6400190ed16160b4c5a386490b9a1bec3d487ab0e9a1e243cb8f5b0a72159c203840b169a162c5a980f7085a113a5acc50f21aa2cfc2a890b716ae168c14f8b5916160b4c5a386490b9a1bec3d587690f2e11747d4849f080e3e125acc50f216e2d5c2d1829f1e8a1ebc5ac85cc9e8b168c7a24b598c8e2d625b4d0b707260e5481f8b689e8b1d3487e84071e891bee1d186e103f61bec29b8b5ca1fb1da43a6845d1e8a127c7c2c40b1f0a2d4a57cc18515f143ee3858218a1f3) (q (ReplayFast.packedGroup 6 0xe7288bc31d112d445633b86850bbe186a889c02918d944464bf856312e5443e0888298a21b067409a801d0169029e10e830e8147029c00080a2a21705b41aa5109866e3992136c26d0b11441e883836b06ba266a883c99106ca26a2691cd230816347a87ec40d1a5543e604380b8a1ef005c03950ed822a0a6205ec35720ae05d405e50d980b60f2286ac12921a3002405246b783fe1ada54ec52715392bd60188af493cf15544f34b258a462c925abc40b16ad4056018820a982f00d460b48d38066234a129c52504a5403e06590149ff3059c7fc41438286403a83dc02b15c1055e01c8156a0470d9c83d4fe383be3f8a3e4c1f120450e8e1d187c88f6707f43d9478783f21e1a78cc4df1e31432e1c0838702da0d627d6c04308423eb2861c52d1f9942c603c909b8aa208fa3c0c6050f010ca61518328a12f17c417a509382de12ba848c2bb057e31e2832c063078d41560e481c1034140b629d83c8a053017c0eb500f84460c3a802c10515b13ff67fe82b1055e369a7fecd6d058e395a7f7cfef1cce0b1c6b94fef85620abc6da4feda0220a6a3f4c4e3019a075a3f3c7e70fd2146241ec1df03d2079441e4fe98eee1d92165c27b05951e862b980c70e821cfc36d875f0f423fbc0704fdd8afe14621c5c6a1071510ae063857308553f3601c8ffc9f6b021c1284fa18cee19fc32c4f938d4618627a7c5e10c3d23fe18e831b11fd3d362d282849e7712dc4724f3985a20a62779c5b308cd30c60839098985716d42f54ad9806a2b62610c19d1ef5306e2d78b34982f0aec1074b1189422c445584c09803a004405a47518ea21c1a5fbcf3917ad2b7e01a8ade97e317641c34bd7806a049a5d5c2d921512e6e043824e96f31c245704b61810e188a59ac1fd0a36432a10bc2ed042d2c9632385c48b97168c2e54b01803a04d2565c277045e09ba562c11102692a5e15e897c95130b641c349fd80160f841ea8a97173a2c9247ccabf173a2faa478cab9173a2f9a35bc3a70ede042c35b477f82220a6a3b9c00b07c22b145ce83d517e11dbe25086fc8dcf0cdc11546bd8b6a044416b829a8b5b0e8c3e480310a421af2005c00b11f22f5a0ead0a5205a0ed2005c5ad0846002c2348c1703aa11bc59a815315962e745fb847d1842137427081c7039e2c040d08183093225122d6c00b03aa11bc59a8153159614bc859400b8016101c26f84e318362c047c88c091856103c61044d381ee1132005c5ad00162f5c0ea86790d0e1864373842309a51b9e24981d48b5b07542498c3100162f5c58085ad0d0e19e430c8f4d0dce30240ea841d09a7137427084d28dcf308403d8b9d17ee0e941d581d509c2137c2508c171f2611ac5cd8b3503fe0acc082802f030605540948bab0dbe1abc029823316f116b63738c0900162f5c0ea867909ba13843438619083a16b2373cacb00162f5c3738c208d6f1d9c35b46e783aa3d340a984a1166a11ac60b400b9de63cec00545ad91e2134e8328a4680173d3461885291eb61d2c3ce87470e321d3c0ea8a8909c2134c26f8c1707623e4c5cd85a500162cd42d68b610b9516b66108c310b4a075424a849b16c2137427085cd13fa12fc098894480171694373852907460acc3bf81050b9a172c0ed81630b5a0a1c14284bf094e0d9c09c876f0ee61c8c39886f520de002c8024f4d83aa19e426e84e10d0e137c30c8f4d212229d27a6c4dd09c2137c24a909a9e7711541d9847096c30ac45b04f278a9e103c25083e6973b13842718b7c91f323e41e78bf6967f024c2ae840494ab16d414d48fb802e02d247cc4e109c60f741e3805b159523c633c84dd0d0e186452a48eda006193a45cc3410701075661081d509ba22e425b88a49173137c45141d583aa22aa186d097024107565b0830d166a07547a78b9d11720abc5cd88ed182e3ed4610830d166a075445c82af173623b460b84df0bb2211460484a111e223e2476c4e109be2e1a422c4e109be138c1e283c70a0e005c202430d83aa30845ce84df09c621145b08f4f08da11bc6158c1717ae149c23e841500723d6c5fb8747061a1d8c00e801902223e845cd85070dfa10142508c08918f0d041bf48b58072231a422cb61108a2e6c0ea8895056230c45ce84dd114a176424688a8908b21141bd81d502220a6c79385091169234e20b8f5a916b2e7460b84e109c611f41e28bf6908b1a0433c865e861b138c2708135001a0f1a0eac30d03a91a660938fcd0b990c3634086790cbe0b6c32c41d58d0219e40ea86590d310a36186830f051a089428c46998cf21a1c0ea861b1862308426e84df0d32211482a88d3096e170c45a48d397563cec45d4845920222dc2e188fe8d33308426e86790d0e075430d8c311756234c34c860f11fd1a6626e84df1192071c0e784e3096e12d482a88ed11ca1a6409881a10346025c058835b108a236c0f580c71fd1234e26f86790d0e075430d8c311756183c47c41d59842137426f8f4d117207542f388c9967e232447b84c511f5232625c84bf120107567a688b9175630840e381cf03aa230e09881a283ab075434384df06fa0b5418688c91186234c18e85e111f1232626e84df11922354462831d0bc223fa464c4b711b6232418e85e120a922e66108b9d09ba137c45b88b5096e22ec2ec848d11713d365d58b9d03aa138434384e316c2) (ReplayFast.packedGroup 6 0x484e13a80baa3ef480c8fb9204a4231aa48f1520f8d56478a7abc0891ead48367d58bb0a417022405c520982f602ea900c4db09ae480222bc5a309ae136422b4fe989ae13642d192051fd2115a902c4d709aa4812903c08900453dd626b84d90b463dd41da52058c8e13227bacf7508ad480e26d84d70a9e0f9a900c07b07d147fe0c191fb1fd2132a8fec183099547ee26b84d9020e11628fcc3e923ef3c943ba41138226008a03fcf2300fe09040b286aea3eb153c1f650498e1641228e5c0cb23953d9e0f68f66a3e70e542fd868a95ab024c56a51f180ca47c28f7c37d0cc147ae009801f0171454e8f582c7056235aa35cc52b0d7145168f7914522a547c62a183c8a3df31d463683d118dd47b61d884631f91411e1a49046a3d7354c1598dc6a11b404414b45bb8a5642322dbc5bb0b6e1a2a8f4c63506b1479e096812f1f913e1e0658f86a3cb17dc2fa851882bf07a40af51e38bf2186279bca8b1e6e22fa0afc15f01c10fee1fd8436a3c31a8c32c51df83de06828eec47f00c60f2a8edc5f9090d075620c81d4a3b30f148c691d78a7e1a2a8eac20104dd474e69b826ea01340241884ef388f23bcc23951d180be0f1a8e7c1e9073d47360f4869f0f420e7a47fc69711fd472e2bb90130f86097a186c035061945d62869174825715cc09548ad8b6a0a72390c96f115a25fa0d6c36b0d2a2e2c82d41ab835a06ac39041b38e7a1ce4391872903660bd28e4c5d90cc1471e2f38660a38b17647c947c38ebe1c5a095c69f0f860e6a092c12b000604925b6c1f90096155e5b6820684db155c13651bb8a5a46ea424c1e3109145b62fe916ca2bb17ec8ae5147863e451a7fac5771fe944d62939014a05b181489a4769820e1da2219c4332059206e28c87e31036123c40a4993933a264c48751c3841217cc2e746eb8dd60e628e0c1c9095d21063bb87488b27164c8d8453d8d3e079442087a684db14f413651bf98860f4462445939f3a164a2a9c0810aa546f62908f00a377149428f8e02a3731484293852d1db946de2d285cca36b168c2e6519d806a315a508c527041d1db67b0889a8bcb1794298438d871a1db20f3ca1103cd445e4c6889a972b1a7c5ca8fd492ab263488b88a8925b2554496439d936a126c44e41e783ce0e724c9c35f13252556193919c91ff15242ca48c591fe255419388c4a367148489551b18d3e0e828d7c48711e546b62f882f2a3570f4c69c51a98bb61872769c49911513b3e7ce8fd2851b0cac3c8828c8b271a7c2c94a1d892e41aa508c1e703ca077c44644a78c4e058c25f84a6925b24b418d888e92ab23fc508493192aa0d841b6893092ab25541af8a1c8e431c8484b4731871a17c418c827b0ce21c9439888d9a12e06ce0d9833c8f97236476787cb0836105c769472b8262069a390c72b0e41469e0e084ea831f047c0c7484983ca076c42451a59af238e41578dd2a34700ec03951a1822611c28cfcf2b0d7a11ca5bac00d16e94676443831d1105466e6ad82b31b9d46662da8298a32f0ac46ba519588c612120f3c1ed03c2079c443519382860a2a8c8d19107b60f8465451919d620f74659518f8f0223ca8c6c53b0789409e0f984ea94f3006c00b800d04463c6c03348f391e629e21cec8d503b624d20c7c369073a409c0c7518b898e12fc52751899dca0f4c76b5187810a020c0eb5185822e0d0c14a51838aae093a8c0c08f03ad45fe2388113026945f609b8310a2f7015c0a45179862e260a8bbc75f0e8145d600d83c8873b077c1b4839ca2e703144b045898a12143c2c4476d89b63fe4316876ca2e30c844be490b9216241c1af896e92170da41ae890aa2df17ac7215169a2d20c428b6c461090945ae0e48f32a0fb0cc42f0907ca2d307241ac5167808204d28b2c16d06ee0a241aa479184020814185476d8eda1e427eec5831fb9458e33b86850c3143f648c836d13b13afe75f90fd1d6545861b7890ca2bf42147d0515d843a0cbc89a515b88c245662428481028a0f228abc3b1075a12024c6d0e71319455633b86850c411f8e3ef87e30a31208e40f88230a31206e40c881b0a31454e6fb83d31be145467fc875d8eba403a8a7d14f064e0c8c44a514f91360c944b8511f86da245a88ac33122293ff60a383109aab3fbc6aa83d916313fbe7f78ffd229e381258ccb19223d453e15982c71b99453663a82b11925452e0df84aea29307bc3f451478272425a7b3c6a11ecd3ff67f78d589aab3ff46aa514587be0f646f647bb8f7601c28a1c0391eb545062f483b70a61271e24989c6a27f0c8418d896ca27b3c3468d8d0f0816344a89dc64d0c923a8a89cc95d064e224a89bc40b076944d60a3830ea1f743ec37f5133803201ca69dcd4918960f6469d50ada15a1c0a590c539164144c677a8d49081a3b7288ec117223944be0ef836d0f7d44b63b6873aa25700c458590d29d9b00c458580a29b4b36941ec8db299973b3466583cf19853b361ee83d71d9944a608f815a96332c6463182af192d3c5e78b8c5ea24f3d241f65125806a082a78bc2af192537e616390c29b93041478b495185aa25426aacdf91aaa0acc6e45119810a4462891c03f00e544860bc8358a23f2c6463c506f8d360794837511d86860a6a88dc5f102721e3a47dc00d11f544660ca80b4a21b010488650f7801e43da837d06f2116)))) (q (q (ReplayFast.packedGroup 6 0x50424243cd8a7e17e41e6498f833a459a4c6c5070809260e03d80a0930335641558dcc829b377c3058de2820305340808bd6917b0cdc45e824092df33e40c18d5892b717e42424955a44a478a471c6051ff90a0e1418df48e271c4c85048d98a8608bc3db822c900b1064402841b1c99235e00b800f2179234e216844d889a09d4225480d885a47c2218c0930aba093a046c08d08620ffa404c6c5085a0eec006800f218a0f22402c4070836104c404800f101a20141dd48218a5e0eea406c41b07aa397a404c80d101213fc28384130836101c1dd800d07ae394c1e4842d1cb12036203841b101213fc8598c9090132024209841b080e396420090b3085a32441eb8e529013104c20d84071cbe0f54402ce590d8a394a400c00702451ff615882c3058e35a23f0c7e1055e0b0472547e19b2e0aa46bb47bd86be3f523dcc31b0b251c3e2b6870f045506360b0836703191ed62ec86588e6301ec0c3841101491cb685182a91e461bfc7af472784f638e2386c4e1202d1bd6808829c8ddb051c302821d06211ac62958f708d1f07bc0d141af8a5a234a089c10715be0b042778ae281c700f408940dd81ba06bc071465d83920d52315c1e90857031c818842a8aaf0d7c7ea8161204105961b281648a3f092c04591808713176c30f43398bf61882191c32322e2238a191c323064e22c2194c52104110c764678a05062e27b2142c955222d0a0e8a98e51055e3682140c52d0a423a0a13fc5250a3e14a4780427da0c6275a10cc4fd0795085610191d4829f1aa4197862082131ac410c40c996920e5413e80c9021243ac018827f163a053c5c790db058e19744b6414f8dc20e54157814f042a25b213fcb49021200c487580c904fa1b840fd8393072a40fc5c7814f042a20144b6827f05462e8c11a8bd31556012c358870c842b07ec140827b042620042ab414f872a0e5c4ab827b12b10426064827d07262b9423b807d21562e3c5c0833721522eba064c29f04fa2d2454386e107120e541cb831d171e08544ac898301922b9403e90ab02362e0419b833904ae2ebc16f819d17be242429585a503be08240c486ff0dda1c6435f81090509032614f8b490062081c37f870b0192001c10a86e1043614dc5e940c98dfe1c645a4803121d60e5410a8983100a0e5c4ac831d171e0a7c13e86e103f62a1c1c4828516da1abc7a684ef09ea18ac2d48aab00a603240288bdf177e08d45d18bd305062e0419b814f175e0b7c58e42838dfe3c941c983971a6e09345e28bd90a0e22fc21390d8829f1c0435987050e4e0ce412c82830652152c0a7869f0f1d0a0e34d90e70ce20c340bf86f4842b0c745c7829f04fa2d2454386e107120e5c14082ed174608545d782d905b62c7403e8bdf006a43ac3c386ff05061a3c1d387fd178a433c5c0833106720cec12c82570fc220840f2869b22351a3e5a486e116da08d455542838dc207ec1cb880d12ba084c357421584fa0a0c1408b4907260e5c19b8b811a6e42ac1268bc517b22b942a683a70d1e149c7af80311fb21bfc3848361042a257218ec29f04fa2d2437081fb07260e541cb90b508ee2f2c01883a90e5a2c7416782d321be0b5c5d18baf0b3a143c5ef824d0a56081c5c086ff0e0a1e74398831d21e2257218ec361063a171a398c29f072a260c1b085c721ce225a396c395072642d45e583a9169211dc01890eb053e1b840838b6d155608d48728ba30e5a263418687b90302435c5ef472d872a0e4c85a8bcb07522d24370847700620a7c875810716da2aac32e8235130609f433d86890c360b542ed8baf06c2263a32ec395072642d45e583a916921b8423b803121d6041c5b68aab03f60e5c10386ff0e0e1abc372821312ba08d45d1831b17ad09f65a486e103f60e4c1ca83970e5a09f458e807d006a43ac4ad88090426197414f82070dfe1abc0828107171e42d45e5465d84fa2c745a4839312de0abc87a427d8e5a2d2437081fb07260e541cb895b1012084c32e90eb00621cc481f896f171e09f435786ff21ca082a398c72d07262644398831b11311cc61c98ba306620b745e989990c162f7a32ec3930e5a1b845a486830cf62b9423b8b8f05da2e8c3988baf055225bc16e8bdf179e1974325899a8e630e4c5d5472d87260e544c0471f805e0604052471d8a4e1c5489a468f872634dc8558bc508262b92309c985133a0c744da45c387260e541678294863315442b641fd83fa01e435742f38846421a165c52b215e46d2164c19d037303dc81741b38b4611720d5d0fb0415059618c827b0be218a434785c30e3e1c743da87bd05960b24309864f0a3606ac3969023067a059401a820b0e0e1b9424e81228357170c314868f04f60c6438f87bd0c9e17c43da8613036606ac3df86d3053e0bac304872305e6451c84b81b703721cc42c684971346084446b8333089208dc819884283570c6413d81aa8e3f1c7c39488d8a44f17e424052258bba174c28c5223872e1614345417382ee05ca903c03b240d3ece31b851907f212c2519d089006a04147d948ef89ae1364519832711dd488626c84391271487e0bc863f06a91f163e28743073d063e190818e82e705cc01143f387e612aa7f8c1791fe118de31b863b0a31487622f8a4ea43714ac32582c3236948663849134a42f48040c187570ef2132a90ac45f1481) (q (ReplayFast.packedGroup 6 0x202c37c8741037a04e43f1423b8036095c102820111c6205426a801b0722145c28285130a1a202c37c8741037a04ec3f1421390321fd40f08205040601fc2bd880702c2062400d823b003e004c3ea80b502ba162c109827b1a0e026c38e8e4884f7006c12c87d5018a13541c8833b04f6200c178c2f10d42202a13dc4d500360e44102820111c6205440586a10df21f7439c85ef103d084e2c58013003e02d43ea87f50402340404d871d1c2507de15885a50b75062640c813d040a080c03f857b0036062413a880b0fea20743b887bd0ff21ce44088f8b1f0a10f44094189840a080c03f857b0036202c3fa87d50ee2058406286f90cd21ce20aec01b04aa09da09ec205040601fc2bd880680ff006c102880b104a04f40ae87f503be3f8c3a0873b0de61d7c3d6807f03ee1ffc17082e30236170440788170a22201c0b08fc50312131c262809710222064237842508720f8c809881283ef202c412813d02ba1fd403f8fe30e761eb410282011c861fbc2e08d69101e200c40b87270a22201a03fcfe30e761eb439c87290a2e081428285130a1a080c11a81f70ffe01fc403851106a6205c33e86250ce612fc4078d330b82186441141f7866220e20aec825027a202c34a8351100e057419f8313046a0e6c39c872900fe1ffc19887df103e126c40c81f1118501fe31487d1040a0804415801b040a07dc100820304f6386c6e28e091c8e0cf4644823b042641ec015807f0dfd0cfe1a88807104a04f4405820504020cfc3ff87ef0e4e35a4401433f840a209a0aec351100e0814100815d039205bc40b84d7067e0c244018727104e1ffa393c3150e4d0cfe3148695040a0804189839b0e721ca419e833f0ff61ffc13d882b9006238c3ee8815103e12543ef47fb8626006c1c8832b0662200c3ef881f0be241bc12c878c86a308141018bde827b202c1028203027a0db41a8816d0fe91fbe28b82050a0a0a7c8b747dd840a08041978d68827b04f440545ed8bda45f22f7c5ef0f191f6e3af8ff480371fec138801a8fb3176430f47d79ab60a946e7401b8ff620d400d827308a11f4e2f391ee85e30cec17782f10f1d10a68f4837e827b0d84403401b885211143fd8429088604f400d8013217a1f4c0f88835040208dc18987d7105a20ac3f780c700de1fc483a883a8faf20d4409880b092f07a434f84968fa720d410087d90fb61f4c3eb81e5046e15cc189850b0a923efc3ee47a78a922e523d0c80b0ee31fd41af8806842b1a7c0f487a11fc5076606387f0827b1fec41a9175040a0804101883920ea07640e081c30f4e476c10a90090d0a19fc83e837f0ee2202c4128803100e205409e87fe971719fc32f47a7840a080c0df81c30f4e0d6241cc81f093a1f7a3d3c67f042910a63fd881104e610a2348c1d104dd10a61388513106a007c20091eb0d2220743d38b690faa1fd441a809b03ba204c40b8573018e0f9421447a78d4e18cc3e584ab08d21962348c81d107220d43ea8813104a031c34890710f4a1e9c3af87431fbe0f9440b8511100e202c1b091ce9073158c412483581ae161c10a483387761f2a418c43b04ed20be2218276904f04c4170480f897e20da3fcc4c31ec114460bc85108fe7160413747f18d36057a3f6c1f103411fae0b68381034d1f9e1aa83510fcb156c5cd469381123faa2f5c5f70a89165634a8b8b073514f61b5893e8a2b13141c54511840a080c31f835882270604089450b8d3e304a281c50319520f64758450387a60f4465944978f4246c21d8c06f02bd0ebe29e8594875b0dec80643ab9fea3e6c273438f89ce3fec3e041ad8bf60c3a0a5c1e52361008665f8cc707a2335a00ac3ad076200548ab84830cea07042758496802b06b41c78831002a2da47df85ea802b06b41c7880f0a22142c28185150fce00841d58015075e0ec43fc847108e62f3c09a88330bce0b7416f82d7064e20d41b68e6b1cde38e47398dd3029639c21c7c38f179e124c24887f0871f0e3c41c8b690bd50e3e7df84930fd906b61d583b109ca11c42e081ad091e37d45e785d90bc22ebc3f987e50fd612dc349880f03da0dac1c78836835b0ec41d584710b82145428185110a161f9c24d8833179e17642f08baf106a209c41784b7035a203a41cc7ed092a20e26fac48d091e1fc26f9c0cd086d2f1634a815e8b2b1a7c2ca4497978a125c24c849d1071125e5e287ed092e1fc23d1c3e50f4537360ef8163031520de31386950ca11fae3f5848f106d06b628a85030a22142c3f3882f106a189c0d6476f839e1a2a0a5c0390a5a10240a5876e9ad317ec1854bdf82da0d4245ac52d11692f6601585270e2a082a5ebc54f081615a232ec28906160c2433e865c829f17ec0a74bd38d4646a23fec4b522a11f863fe87e08bd7145428183ab076211cc2f58470979f00841d58015076211cc23885e102692f2e3568fca831b026c0c645eb826217aa5e2c5f922ad2efe0e481c103452ebe0b7903a97573b5c65f8ba387b23b22331c0d70cc52e3e139824e9703295479581171e652db65b682c30fc12db65b68d5d055a35325b6c2ab058a37425a4c499112922de24e8497116d2c76613841915f90246048840495cb14fc2fc8b7a901310744044283a2a60a0a1cec39d13612b8e27f90dc955705044ad4a878bf24652502d1b9237637cc28d8df09337) (ReplayFast.packedGroup 6 0x14e629c8788850f16bc14344e3820a4262270c01d04a1137e00690348017002c3b944dd85a61dc2093c105054a049a1fecf250ec62c42192c02b0595073e29682bb1f99071e01e81348017071c0e78b9d16a20f5400541cf838e2a6c1f0800a838f002c19283fd0fc6138c23483d507c2137447c81c7083a23c20e3c3fd084612840e38b9d17fa1fbc57741c7839e046c0e381a109be2a440c1888a89bb0ff426e84e109be12642498a730d0e2fac250841d17cd1fbe2a791351e922ac2343cb9d108a054c34347e3864a27f423784e387b60f5427084e317860f845be8aae8f6b101c8614687957e128455c41b3a3ea00240d946818a560ac48db46798586082438287030f3a1e5c2e6c5cd09ee3ea2192c67909ba1384343861911e50c8e1918a29119e0c944f643fd87fa137c34087b50fc60ff42478f828f6b13744d8468187fa137427086810cf21ed446e47e39e76237a3eec7d1127e12dc49d47d18972131452944d381ee44121fec4e309be1f441fe84dd09a61f723efc00d22011f463e887dd0fbe1f8c606840917b91f8e20a840f17911f7e27f8f348fbb1f74582841118191f7620d840f15e51f4627f84df09c63e441ff87d1001e0eea3eac11b08e91f463e88bdd08362ba23e8c415082e2c123e0c5d91f811ef6465888506c2221a3d1d19b058e465a06fc695098e026c06f47a18bbe175419e478583363cb23b8c111131d17f62fe814109051dbe1988f4e8ebb13047b0472f9f4a44d2393c2c71acd16562fc861c89cf189c25f859482bb0574273843f0df3206424c87de8dbb158c2c9468f897e1a3a0c6c1dd098e0632282c45f0905139e28287d510162064409801b00fe0d6c37c87410db6139c3af83d71fe9144e1e78d3883c31d740f045058dba144c00f840123d61414009883310211b7600d8255105d1afe03190288d6337ac1598dc48d430354011469d88be45ac825468f82c63dcc896912e8bfb12043c085fd05311176083845c8cd30cac79846378d0a19dc30d463389d60704825462d83c601bc36e88fe8a7714ec8eb4015802a2552071c01501c518a600a92248bdf005490345ed802a3eca2e1c0150c6d05ce00a81728b7700548f340af802a02ba2bdc015204915e600a91e48a3300547fb428d802a0a3228bc01514f1144600a91928a1b00547ee44b5802a457a254c01521090a2e00a828a889300546984447802a40aa1c8c0150af10d4e00a8fa2817f005405f4351802a3c6a19fc0151e39008e00a8022867b005428c433b8c8e15aa178c4f70f990bbe01a81f684030814100832d1ad10bb6799838284f717e459d4259839a1dba12bc609143908ee0f483a083db0db440741e189761e8a0dec35b16d9063e03288d882cf18cc32c409d8bea02720b0c0310d6104f60439046827704442e14137802a095400d8fc881bf07940c7409d8a12456a03fc01502c204ec04e807f0a2e1414289850d01be04dc21f88191022202c7b084b5102e3ef440d413780fe027428980df003e10047f08161027a006c4088813102e1ff440c81f1089247ac0de40df82c204f409d807f00360e4410282010476078480e84d702ce07b43ea80c503d6095c04b8259102615dc83980df0da604dc7c5872906221f047bf82ef1005096621d816084af01fc0b086a51f12007c2898259087610120f6c44702c304f409d809d00360e4428b85050a2614340ae82571016207440185750d3e0bb440c84d50df21ce439481ed210605bc40b862d20821e343ff85f102c107b60ae881d0276202c17688190df21d043c281ed10221a7425a827b102d0bb60ae809d03de01fc2898445102203dc0de425782ba03dc12b427b813a01fc78c816f0cc211b434742578fba081410088e302ba095c22288f284af057404e81ef00fe144c0de88108277027409d8257210605bc058801f0a2610f42028259813a01fc0d3901f0cc1095e408851300fe027409d81ef037a03dc09d416182c2208a0dec407034e0694787900b0f9504ee09e87d510160d7412b84d702ce07a400d80c50722081410087ff02c21f7c40f869b064e0e843a081bd027204ec40188e31029095e09e880b06ba01fc0ae86a5102e3f1c2f387fe847701fc3528f89102d07862218818831317e48e2416180fe08142ed833105c502763fa81e10faa07840c48205040601fc2bd880b0ee2077c102820300fe15ec4038161088a204400d8275103a084c34f8fd3102e1d0431684bd0e6e12a45a68ff9013a3cdc7f341e1840a080c03f857b100e095c40581e102c6135c00d81dd018a0e4412c86bf037a08ec39c87170e5e200c8e783991efe199417687c084b3081410082591006238c40a813b0fbd096609c87de84af062403f8213102d08ee00d80c50722081410086bf0e72473c1cc869b062635a440f42138d4e3e220f0c1e106be202a0f0c205040601fc2bd8771105106260c48205040601fc2bd87a0831320643fa81e1040a080c03f857b100e05840c48213040a080c03f857b100e371419d801b040236ec12b82590476200c40584d500360e4410282010d421be43a08739037a17b43c6423b8036095c12c84d507220bc2109c8190fea0784102820300fe15ec40381610312084c11d87f51016006c37c87391f163e1c40987f9087a204211dc4d500360e4428b85050a26143412b823b1006))) (q (q (ReplayFast.packedGroup 6 0x10b486290d88c370e5430d4e1b85d2386c1724fb38cfa19cc30c4f7d9efa2e4a7b5c6491ed53e0e44e849513593df690f8b3e9ee714242334f398bfe14625b6cb6d05820aa46b94b6d9c8e0abc6c94325857a0c923c8c1e50f212a1e8ba8b6c820700bc08147d18a4e0c62261c4c30fa1075601981d48f7316f47be43f38c760fca0bbc5b51e7105d60bb817482830504543454184221502084c1fb02111e462ba87b8822700d4089428b8f220a2a6c3c2c10586361a705cf73134d281e6af82af1c1524d613a815d1f0524a6503893506d60db4494493593de0dbc49a4a0792a628ec1b48a028a331e4428c48c5918a281a7d2c40b1d253e8e08b81d691db104c74947bf8d2a23b43df4a3591aa124c51a4f91911a124c4a24f8f8bc60e427c4c33f09093e0e1c88e488ee7104c3b94f7f8bf241fa07cd14f115245c44d340e981f203a2386c70d0d15241e4bf890712e13d8688387209ea73d8444d4f499e9245844d44c899ea6268a281d14519120b042814f7d868a0a5a7b8c345059a205a7a6cf4d11351f861c387e1070105163c08f3a815305140544f3b9e763dc44524f7392360db44ed471b86be1c6a72cc5d9238a19f472c490786da241a7b8cf3b0926270a7b4c8ab098222727b0c8ab06c222627a9d11f13a91a6e34d869513b53d36455836d10fd3d261b5836912393cee245849911413cde65983d5195510a621483869da7347420d8ea284af095c769906a8a831b842a04a9b95360e02247c89d135a123c4d8464f8d2a193c801905a9e63478c234895a9e43072404a83509e3b0e541a8802303ae045c18848d191a2235278dc2992195180630085449c8305047204f198726075a787c5d923c11eee01587ba9b7706746dd83869d930b546154dbb85a636ea756c55b0499348e7568d229d571aa430c86891d552fde1258bf70a3d3aae354861924223aaa756c4131d593aae33e88129ce3238c8f8878091231ef44484e6f80ce15ea72cc6a50cb5394e1a082970a1e3ed2725c245068217fc1884e498abe0cf2709c3871c260e121f8c3f10abd390623184829a6344740eb463986b218e46984e39811210da70dc28907090d4e7d0835297bb0e4c34587ff17b937d633e8df497cf2f9c28f4e13859a0d62704c68903a646ba468c48b11a102be2498a76815302a40574df58abe17fa6f6c63f2241310e0cd8c4297ef005c5fb4deb801a02e26ddc3590709368e0a98ca48c3717fc345432d865a1e8430d4d679bc6370c1598d4e9a5f34bc8df83df235534ce00583c6982737846098d8490231a8c4084bed97da459a697cd2f1a6a0f6462045fd835217f25eec63906791c3638686010679144e2898d2f07aa34d2289c3db0a2528e651c8ded07aa37c251cc3db079e37da503ca0717ba28e2698c63d0679341e0ac815518c1340668d8d13081e345a67dc60b1a3132266448d9f18be0f4c6d14c8999120f7c1e88c589913315c1ec8d988bff180c2ff833c8b03095400d85850b0218a48b14c43a20a02e40a488148ab315643454c13855e3902606c6150c2e1a2a5fec3e107aa310a141c28316320f7c7f74bf7803a0522303c68b06b2203c3034bf184aa006c1cb8251067e2f9a5c3c80b0332064c5c34beb901e3c521a3c34706fd2f9e1a381d6969b34a45a68d1e97bb0c7c46a4bc3978618443078ec6979f10b47c74bc997923ac41ea8eaa97930f3c1ed8eb896db0cfc83245038a062db47554bc39cf2182c73a4baf8c1632da5cec545017d1f9e04387e70495021604280b49737072c0e181a2971b010c21190f8970f05240eb4b6d9d720f7c6554b519cf20b1c6bc4b4d87be30fa588cde907be31aa585c4231e692c1615f8dea95e7205405c4aef8d523eec0a7854104592ba60888022957f03cc07281d695732ae467d851b19f12ae629085271a912abe1ea8dd6953707bc0b681a0952302fc32c4a798bc22fc2529cbf7211128764c78706916f22dc4be417382e612ba4fec5c30955263e01786e50d9e43524c1d0b505c9255674d81831a29254689a833b9ed20cea4a7cf250ec647d40048458927f00c458588fe92770cfc24148ff8062260a47cc5f922b123c62a7871c91bb153c89348d9901e0a62465c49314f5230e2ac8404911719342b5470f8aa21c3a3c5c5c309611dce03d877289f73cac2cb8b868367148c2a783a70942168c3c584fb0eaa1d9c0d940e981d2075a442ccf51bba060c6a7417587ea12b20b8c17502e2008a422c61d0bea0a623f0c1ef100d1ac63f086b11aa10fce22f83f290770d0479548398a5a450a41ac13704dd20ce1308430905f06440eb482d977a0ac45c6482b867e04bc82a482983be0c8489448278662187a288c32b0a21209620083ff0ab212ba411c1d70af6206a40fc5f90c411afe29382088017002c35f4669801619a229dc00b0a752076005908c9037002c798451f8016147a37ac00b0de920660059222902f002c7f648158016461a2dbc00b0b6d204e00591d89023002c8f9480f80164042405c00b20a1201e0059058888f002c223480380163d4a3e3c00b0f8d1506005854086a7002c1a947ff80163df2087c00b021d1ff60058f208d17002c34541d78016075a3fdc00b03223cc23fac00b0d7e0f223eec94f0fb91fbe018802f1a9d040e081817d02511f8e2da89508ee73d7c343c031213d) (ReplayFast.packedGroup 6 0x3da600e84631f1117f63c085fc94bf3da445248d9a15e236237ac0bb00821bd2412c8250959254e06280cb10a920663018818907b20f4443431f83060c7a49ecc7319b60ac464847dd89aa136426d8a5e845b150411644fb89f611ca17cc13905f112f625e87dd127a254c25d894ca09f3adc1ea8ec09ee3130c88f8e430726203a722cd911bce0abc722492d856a24b2725c2b90efe390a196c201065906ce20781b28ff707343fd46798c9219e2261d04f057102de5ba80b6897b130c25e481f8ce63dc2300c5830c01091e355881e819f033c1234ae9840a2ba2303c3930c0d2fc65f8824e8407080c725432d8bf60cb23fdc1bf0ff519e629186788cd30e543344f718cfe3dc2327c36b0c9d44864ea89c9097e245a88fc2b9221e390a04ac1c903a2025288dcd41030e0614673511787b232c2880c22f1db609da580c00f16013d1e5ce868a9af304bc0968022981330248b34d419af239cc0c18d0c869b0d34345411785320a5c08b8d409b2f01a47a34d87843a09da582c90b12e128f61358276858b087481642b9858a365c15c8b051aa10ae615c82b71ab90b1651e8d871bc60b146a74fb18cea3ec26cbc2bb056a0af46cb50fb86160c2487ac675234d43c60d48474a1d73a8c3058e9ea1cf089418750e5822a0a5225ed18b097943767bb81a6a1b708bc18850d788aa1a3a86ac3331e7e23ca7cac1990326200a4f9c407116913463bd84d086cb0044899427f86ca09fc7ca449592fa27cc24a88b0a19f01ec08450bf85fe0d143454eb59b120b1c75a50af87260a52699cd9f055e393a5f9c3db079e2fca2f7d0bf041102de0ae80b70bdd1fa63f48d3296232c446f24f1d88e242bc23347bd8f7a12744984a57998a0ac464545178a2e3c72481c197120512f652b84bd150543162de835680bf017c06c50b580ea0292857d1a108f142b60c181871b2542a63058c78a14700b401b8c4ea13f182c2e340e5a2ce0394811488996863cfc59e434f893a1244444425985fa0bfc1a7825903ad3e467c884990916222284bcf13035211ca2dfc5bf08e11a8606886a0a11b113c813844a8c030f043004b4781920f741ed8ac6905b20b45a350859cba10346854095812a0cfa83ec0d1012941ce29b81aa9f2f182c5dc434f83ae0d3c51d4a1b86a20c424f5c1811a890d9613f8f9686bb27ac1b2836b06ba286a7cecf9d236127be33a907293d727ac4f750738cfa1a1438642ad98f20ab46334f9d9f3a1642838c0090e3d3ec633e86850d121c3278ccf19053126564df899f06c2265237ac19715e513867d88cc3083631021a6c55b069a138437a44b38b8612ca737c1a51e0e0f147374bab9756332a837c85b0136245a835c60f0c22352a82dc00b03ae1fd40688022a05f205481750598222205a7f8cded08623fc2348c69103592eae20d84191755159e1e283c70a0e159a828d05118920f6c620505187ba0f8469a43cd879a1882820c2751f7e02ea621c0bb0172005c621503b90fe0c6c484484f909e20fa81ac89d133a0c6c4c25033883e1a4a818c273086140ae89d8ea90c963a82814cf4122e60382427c84f10a13ff62fb8ffca04b2aa4568864915991c562a887149c73106465f4937810638e2496c2c31d0d0c7e496892b110e0c7c49b500d886210927d2c55116a53c860e88f209e0b214442f8327107d314e6298eb39d66105c20c8ea09d67346c20a8d169a3f243404d8850946b3c1468f8eb308363aba204c409201a10547d24903825a0644005802288133a1475084091d2d234646884991469123647a8901091a240a811c0b722cd266e2eb85e306790a7614e90b5133540868bb8ff4a02f405c74183e11935405e1ed83dd1945404625c838aa01b3a042078e7c98a73a14740841b1a1d1c562938715041d285665382c718a5233646682bd054e319a466cc97054631e219dc5270676082a448d0ad04151ef63de889111b60d7c4664931926228527f6d1f11fd9402608a829899730f8465c5003853e0e1a7fec67d0bea24d27fdc5510e39231e16988c6848f091c1374ff98b0e198c06b91d29fef067405d45ff8bfe0c3a7f6d02d078a419429f830e9db7161c76d4deb8796005c6f54fe184ea23ec05d843b07913b6e06b826e9bd709d41e283cb087637aa6f7c41f017127d612289f49ba717fc1854a8581ee2e322e7c19d168903ce08a829c81cb0394079810e8b932a1424a8a7a89df173c27785c899f733ec68e47fd81ca1ff25cec26523052d466508647194928f65a88dd29477045414d4a03853206a455549eb93d60d845014a159fc228541b38a3c8ab342042ac4a1387823bca1b2ca1306ca28ea515c183131d27d609b87f293db3e845ce46b18d6237ba499c52b1e01248e1a483808d633b6c1588e4c8a7b14f44f6892306da27d21a1c2fd0686075a0dec1bd0d6114f629e8a2b06de24ca29ec3690a793fae5b68de89fc324c449b4d9d830e06046ce4fdf8c3e11a49134fdd8d1219ec30c4fd9833606540eb4df58d0a37d27e7c4fd1f9d3e8e14d8589102d045608a8fa2938f3a9c1588e3e86731aac19c48a19142271c45448a1892212744504fd5892225da7e6cd831bbe0abc71f4fc9a33216d478cc117022a3c6414b4fc78aaa100a2acd093070515562aa85589d1b3f1c74183cf1d193f1e1ea83db1cf53f168ed8f3a9f7b)) (q (ReplayFast.packedGroup 6 0x2194797412b9a6e109207acedd07ba3372073c30104d902c677583d719bd027604e866101ce04cc222809d066202c407a81ef04e2147c485812b065e34f481f8f611e163c4420380db1e76256c235827f14ad03d6073809d025604cc1988661120e02c420380db04e203ac07e881b008a09fc21284310ab5027604e8fc11f2604ca04ec1330662039c09580f5016209c4197831301d6202c222843d037a10942188f3b23c602743398f1a837b0e04222843d06b611ac8408f3b0bf2478c240868d077a06f2149cff50f863e120dec1bd093222ac27c84b7114506f64dc89a312ca40841cd40b181ce04cc19880b1025503960ce80e481cf06f433081330662039c07b81ef037a0a4c69e844b9ec246420dec133037a039c099812b1f7e3ecc19883810526064c07b8271065e08bc075880b08961f2c2188f1b0b7e0d62225c0eb0fc23ecc8b184710352432c21882750896123c30091dd1be50a4e073812b04e204cc19783311f6647847df8509008a0eec280910f226609d41498a5e8697227424c89b081cf04ac099833101ce03d47d991c9120e464403f84df08d601141dd813502e613f40a084bd07960d2a07ac13306624482073c27508821aac84640b1808202c407380f51035156e2f88b4d22562c42099c13308cf111412b43af849e092c2ad910a826704cc12b43478ab6093a099c13306660d1c07b827102560c4c233866103e60ebc3348d3d220e4642233c44103e608bc07584668cd3241c8c8446780fe11ac02283bb0cd23cfc78884fd1cdd0d1e07e8133066603ac09583470326075c0a388a0868f04ac07580fd021e04cc1998271045e2c0409a8a8906fe004c02283430a62238c3f48347049e10c4283850f0f16119c23847e986fe18d47e09168826704ac09881328a3f3c4469e851e826704ac16c866102560b6412b813308821fa42dc91908fd309d41dd846b09fa423433a915911411e461eb83e11dc5194e0ce82d917d902be05788fc843308641dd45f19c5638b22c4ceb51bc912ee5b88cc4878b31d40a98d58871b018c0a4419fa00a3182095c12b033e095c198832f2252242a095c19f01fa09c40758275088204ac198832f0b1104ae0cf866101ee067c1898441088a069c450847508be16e413a86530255067e0cf80f704ae0cc41a986a323c63cea1a9ca9b070d0a4e24c8f9913a2268c4b28791131106f67e08f92833f11040de80fd01ee09c4075822f033e0a4c19986ab241e3ecc40942938526238c1e29065225a1fa20cfc441088a0d6c1898275053e0cac19882cd06a6067c1be902723be1a345e7816f025645ac1c680db0a92127489d88a3097622aa095c9a7136a275c4de827d02550e364b3898b1376265c4ec89cb0be215dc25d838c86a740041ad82751fce0e143298ded1fe22f9c23f9064837b03f413880eb06a6255c198832f12da242c0de85fd1e7525b613a84410b131aac2c481bd12ed255e4ab896c811f0bf404781d692db0ccc3c088a092af0d4c12b80fd01ee1cac8008eb90b73382c24e8f4c86a709c4117835306560cbc0a280fd01d6110414988e311410a4e13a82fd05261a9c3f0429385fa04547d182931a610ebe13a897d12ae25c44bd88950a9215d41d7435381ee03f413880eb22de45c41a9450984ea255c4b8896d12f622543c891e122210d4e199890b1aaa08148c28f1921ca1ee428485010b720d4c87e5171866609d422086ab0b1235544bbc6ab23c622542498976a2df09c4198825701ee111422090270cea19cc353835b04ea228424381c920aa43f42188fe70962194e24e86529fcf25a44d389b513ae246c13e8fe68ca709d444e887f114622ac4538653113d43f68ef8e1296930f5c7744b0587ae37da4bcd0fd1349242e5a4897886c7242c1b18b04862328ec18850c1a18226a27b3c99d1ece26c227cc89b1ece2292278c4f909e215b24f6c6591f8227b28b5c49d1139230e4618424a2cf30ec4028c949187059c4618658a2c3126c4eb50e5868243928afc5271fae44d28adc6a7204d455e29d83caa2870f741ed8c74a25b142488e9076a22f149c8a3493d80f647d23d1c7a31cd2381c1578db686973adc88b8ec0811f023c1a58b071475045e2da81168b1304542c4426d84da1a2a156c2ad05520b0c64b49079e92241a358d12d0d620f7c49e5009882a22d24c6c98d07893fae0d484708b1340242c488d893032db44c08fea95bf041456f436393220d8c4864e2b98fe0f7c7154a5794ae0f6c1ee914294af295c636cc6d07c237c28a9caa315a207dc54c47c18f82471252bd12b14ae0f847174ebf968609bc76d918c9a47348c75f5151a2a234d46a484151a8945468a88edd082e3bf28a8c41b08323b5a8a7ce9f1b06060c68c42eda1020bb28a6cb43046d171628e85c480cf0bec03351479caa380c2918e049cab148428e851b1c0d3236646914307ae395289dd13b1a8918ee8408d3704a218ec2555143a29a337a72acdf71dd60ac472a4c8d87aa0f846378c8d0562333289dcdff1dfa1dcc7785133927a0f84896cdff1dfe0ac472f5129a1e206f2637c3e107aa31ba499c20f142224ca2e2c60b0b8944861c3837f0c6a478279bc10515e9245648a91209d733cdc1f08e6187ae3ae2700ce011b5e0abc73051278cc20dfc31a8658a15f0674811468f936e243c4ce868f135d) (ReplayFast.packedGroup 6 0x39420784131a8a102c76b84070f76421c77f47bb81ca103c6d687bb02a6055466b82351d3d1eee072840f1b5a039420788dd082635142038527058e03dc01a820f0e0e1b949048124800f426400387ba91bb03942078dfe8d3304142d2869890832aac79f829881cb039469f841b1de103960728ed1082a3bc23b4c59908a5039620387691b5237ec2358eef1de211bc77b80e519a21c4607885f3a08642e4192c1310e2103963238c0500560c9474a80e51d7a3dbc2f9921a81cb0b6407247699bf6101c3b48ef102f621048438ef69083191c16387870e0e1c14372879d024a1274277476981ee43fa2e5c7050f3a1c1c01a82c70b461da42e5451184ea4182100c2010a21033e09d8bea803f007c06741ff875207fa06ac52711b9033606680d48e2311dc388482f81ae210237ac4770de9207e0088f68868f0d1c7f243fb8d4e059a068c0d107f51a0e341881e816b010405a819708ee20ba3fec4770ff9240e0208902948b3cd486e451d8a3a427a288c5fb0a21210e0ed81dd03be210a4f7c91304ed278e88d8d411a2e06046c04829890a120c29f83c88dd707941b486eb105126ee0c18f90932f3eec8aa855e92cf0fb44b38da092db03dc34243ed92da318c1f68cf10846255a4c4c0f112ef00fc1e943ed9aba36d42908db7226a1bfc79283ed07aa369a46ec41300f644d446e854f08261a3425f915e92df2de43ac496d87c236d24b3c3db1b69252690c875887db20246d584130a9e01ec346915f07da12fc6d849318546009248ec3c1244d211e77f8d4b030636d2416c96f1bfd1c865a18edb23a23afa342c0891bdd03560ae84770386074404180d51af240ba0ffc1ff21c1196e7b4867d0d0a157c7d8447796ee196c41686e10422025c11b872121be11dc280842321651c8648e82e30e4120b6855891d0d0619ec0e686591b75196e2c5823502761c8416c865b17720f84554465b8cf61a0c48e865b0d1218648558393105a04c4498482d905a40941f08c2d0c92309a416c82d0c162d74563891b184e00ac423482d96ca30cc5c48ad10056154442347218cf61a2448e86190d060e4c4a4865b105a25f43908f97177920b61c99107105924762378b4708de24724abc0ef2205252685581cd033a10a248ec0c900822fcc07883d2923743cc6134919a05639e473986471ced245e2098f5d00f6406a489c261046d203e8bf847884b3203c12c491185d2243e15c897c819f0cf422480ce921b27bc2404243803a003c121883492133c846fa830e91ff0614092456f8a5600ac87443d380b601ca012cdd1004a1c1c3a6890f1ca224344878e511ba239a429380250e0e1b3c48480db01f603dc64b8d0b07a6201472b88ff225615bc70f4909921e39444848e5707a2399a484c0250dfe3c944848d0b1ba2243c72880390e0e1b3c38187971cd2149c5528e5d100a15bc2168e1f089e162c7ac4909922200ec4844911921e39446e88e690a4e009438187970dfe3c9487c8e1f241639742058bd70aa6162c213844e8f2710543c9490f9ba239a429380250e061e5c4888e57101239742a7890f0b16244c2b4490f9222395c4048e5d004a1bfc4878d0b01ee108c02190f91c3e39a4792844f084e154c489c40f1cc524461ea8e66921f37447348527004a1c0c3cb87070d9e1bfc7928031121e2a947338e5d10120f5472b490f9cd220146e88527004a1c0c3cb86ff1e4a107472e8e6300f63cbc34684bf23e924362038838804b399c6e88521173e41ec1948ae1202a449464b829f004a342c6bb8711217923fe6858dd11cba421447f49099212325a0c7c18f168524261f08e668ffb1ff460447fb833a1ff4886471189be015400687fb032e200a210d1350e3a1c0427990e286cf108479a431980f21c443658797214202941b38318920b107c2b748fd91c6337c1ed8cc491c70f741f08ede9147107c05d489188063a4a43fc0bf1c9121966bf8e3d055e3762423c5271121210675f8662903b0884137481b89b2135c52247f7843e09da133c27704ce08da3f4c44904ed1f0e56a8439167d1e2e4208f5a8dbb436c19940a980fe02a4788468d8062419c80a466996f645320a6c14d0c22183c702462b830e03022c9c369018115c607d809c87433fe413b425984b23c62188c1a92102411217bc807062106262268bcb089d030643f80c10cd1030e3559026818303042498912818303044238445121e1b7448c8441122207cc48681e501860c4c81d81099fda1e02061c68d20022472060c06f0dba2464486869f018224142ba80c5071e057c1088313205a40ea060c6dd1232243434f849d1236078c037862b0872243c3fb8255031224742b1915d121240ec09c815f0742164c06080c30e7a1d0433685710dd21c8c36d82f502b60bdc06e8105005e04220c4c49d0312246a315c919122224343158497077a1e0481d46dd893a246c3558275108e078c037843f122213ac0e091db077a3d04369875b1fea09cc482468d8ae61b72334c499122d18ce24c88aa8c030a5414b801d160d17c68238f468bdf154412045bf8a5617ba2adc31b0642278a28fc6771715142620a90c289f3117c31984eb0cfa452a243c68b05fe20721cdc05501b10c061e0848684db0f74136427f89262522136c3cf199102c605883d507c233320decc6f160a31d2099c64709de))))) (q (q (q (ReplayFast.packedGroup 6 0x60c563406d958a3c0c35c8e550f92047403683e1159901b60fc90890e0e1c14381879d0f2e13c42b5856d0d7615242a7806d09de335235cc82d0d72211c27b85a51fb63422562cf03158a24cc1f08d591b522b746d6493387c236ca106c20d12652b365938c38958f0f846a44ac5989e316c6308c3701aa3172069c017208e034a560c2d9046d1ae641686b9108d2afe2c282768e4f359c393896715770abc012472785621c9a554c5271575223e6308aa91895207635386590c6a19845b4837e86173ce4185801d102d16162c2881c84ff09fc4474abb8a46378a55ac9a7093a226a551c33117a52a7e74a8ddf01aa3a92079cd59006e37c203ec07d01e52a6603e9148952701f47ca47fb80fa1fea17bc07d05ed243603e890c8be301f42f840a980fa02a2243c07d090d2a3603e9156811f01f4047425980fa09621a1c07d0685039e03e80e6947701f485f4a0b80fa2fda4f4c07d18850d3603e834c920701f448149e180fa41624ddc07d15e524be03e905a923701f451d48c180fa3f1a08ac07d022922de03e8fd88aab01f42aa40e980fa03a2386c07d0e1922c603e8c0c911b01f4577484980fa2afa3fac07d0fe9002e03e800a8a7701f429d481780fa205a40ac07d102916de03e85b6902701f4409480b80fa202a223c07d088d200e03e88028f8f01f43e3410f80fa043a345c07d0d15075e03e81d690870e0c050483da096117c8e0483180fa09d40ae8f6d0f8e266a3e4c8a90a92229a3c9d09d20191cce15182bb1ae635ac1e88d6c8e370a8c15d8d728dc33f544be46d1857a259a095cfb502551a260f18ffe8cf72d6410987c90b97030438d90c08ae31484839456780fa15c22adc8b1062a230223bc55b06390e4e2fc904a86e71a8c2ec807d0bf215c430e4337865e0422120c42d0acd000619b82a90a4e19342a883730e661cd479187050482000410740a19b2635446ca8d91014233a406a85cb1b1902866c88d51014231540158d950a4e0e4c6c4842315c21c0c3cb908712ce191c79784771b19172e0508c550726362423bc80907b2362a1cbc0430d09028605083d51b1502861c98d89014225da1cac60b12cd0e4e1ed8d92814302846ca80f719d2106c6c840a181ee33a40508d891b2a14b46a840a181ee33a407d8c55004e036c6ca8393072a22744ce8d5103ca3f4c89a873904e21c1c7c5895f0d9e15d4050439581ee33a407d8c55004e036c6ca841d1b1a36442a78a8b0d8e1b44792879b15621f346c7846912cd0e4e13a89b3114e11141b7c49913a1027603e809c854333a467b82bb1a190a760228ac484bb10f441841d3856a0a8415b8d4c839b22ec1b68880838b07140e689e106da27a20e6c36f06d2282a0e2c92b123e0dac497413b8c8e13ba03ec25d027601f4370821103a60e4c33d81c5039a0e5434484eb1c1223cc8b68485053a08dc234846b05ca25dc45b80ef23be0dfc261425da11e04ee09d807d0a5e2c2c12e8b4d027601f40e2846f039a068434481d308d2121412e82350cf607142758a9313762b0212ec13b00fa074c33d81c50d1211a4275848511e60cc42ec839307023d841f08bb8827704ec12e823515a109761f08c2c827720f43c9813b046a2b1c0158c271236082c38187970e0a1e7460e86470f9a1a0457e8b9908ee097209dc235107a1e4c1c983970b960f84546813b15261e1c3818797159a210c54f8b93156a0354560484395d62b0209dc0310276432455145cb907a11dc82e8793072a3f7419983e10c160a7c549820f0b962aec85b9152907b08d45ae83e115311e4e2908b6e813341a404c888c84bb42dc23a40c99086212441e407d968e032403e847715f903263c98b3f168e2b1c5ae80c9012e2cb4598825d046a2e645d382a3163a430a596c0c9012e2d1c3c98b5d163a37e46168b2d17320abc8614b4d846a2a325a3c3db01912cb61c9839516592cfe1ee80c8962303ec11b479381920f6c3c94b078662095a3c9cc27123603242928bb916ba00e410587030f2e1e4c60e452d8a5a00e410587070e9a0e8a12ec393072a0b4c81f40a1a1a6028403b825c8af7010c2bd81a2960b33641f08efc95573ec47c448dd91ba365467781871b5d2aa60c18cd8951343440914a5788263d7234cc15300521a624f5c337010217ba46ec8dd030a06046a348dd9a56060c76148bd834e0302411c823030a060c694482393d63b02099c52302651f3e0ef87aa8b9b192429185cc8eff16947a84683834e3f0c06045fd95aa487c69b45399e461c642d288bc88b70e9429c41cb817e197a033c003083603944048ee4800733e457e80e5080e20243e78ced008a11bc6a58003053e0ac415e82c31a1234646948205022217f4341846b08b6143c28090b30efe119418881730392072c033477f822208140468403002e04d40cc8b8705fa208a22dc1110d06443c88e877f095e023409a81990685000e4048d3911ba11bc6a5852708d635146a186470b4646d43d487b10ec61c2422d8003041d237623e846b1a851f3e07288091a721f3c6a582c70f0e1c143ce8d450c8e13bc3078d19101234e41eb823518911f3e203852f21661eee1eb8c4881cb039420784131a8a101c3dd871119ae0394207840708163b5c3dd88dd0826351407b802b08de3bfc293846b1df2082c2d187050f3a1f3c7fb8ec08f77) (q (ReplayFast.packedGroup 6 0x2c0a016c033016e2c0c01683bf15f60fa4578812d90122bb41ea8afe816f0fec1f083bf07f60f54305812d08ae02dc5914457805a0efc404845715862adc1f48ace88af262401640b7805a108c1df84d709aa2acc5f78bfb01e2191c1f48b4f17ca0b1c05b84ef02f6197c3d743fb805a108c1df8c29183e0fa4603880917ea0f5c7ab8ac8825b00b42118711077e04b41fd84cd18522d7c22b876b0e1215bc7d58ba90ca62eea266c02d08461c4409683e107f70efc2d18ac9159e182c22b87630f522c94561412d805a11ac01684230e220efc55e8c19182a0f645f4880918020fa4608402d805a0f74096402d80662b9c1df8bdb17a20fa45e38647005a135c26a83fb099a05ec45143fb877e2f6c5e883e9178e00cc573812d005a1df4384847920660674294412d805a00cc1df812d15ce2f6c5e88aad07d2181c5e343e9881e47da096c5ad005a05741fd8c23158617145978b5b00720fa46018089206606440cb812d088d1716611802d006e0fa43038c0287f7211c1df83fb07b600e45af45ad806616b401c8ada805b00b407b80330ea100b6019802d0c5d14a69068b4a87f714a41fd402d805a1712317c0f715cd171607b85ad877e14a40198b0315f60fee20a878b24090fa62d68753226d05860c18787058e2872019c3bf07d2148c1fd803308323dd47ad874b0ef2207460883fb077e0fa4019852308323d6c3a58779103a1d3c38487471e462d6c7af8161053e0ac45da8b971e5620ec19a90a117090fee1f483bf0eb2205c1fd841d0b8a046c31745c58eb2205c1fd841d0eee11ac59442f185e217121fdc777102e0fa41df846b07f62c345978647103a1df43bc877b0e121e643d78f5f02c22bac340829f01422c4c41d8b1687f70efc1f48759102e1ddc235862f07f6202443d43fb87d20efc26c8647083620743be87790e121e643c38aeb16822b5443383fb10c918be5aa8c031652207431787868eef1d641f483bf10f2300422b87650eee20746014879902e0fa426c84d5083a20244a48879128e23fc5234947890612040e4903c90f3202443c905f0cea13e243cc3fb083a20241f483bf09b6136443c8a3f11ff106c43dcbef07aa307a43cc41d09b210fc22089c111fe21a443d856310f123fe26c8947149a191c47f49478136252c2b18946938307c4849867309d5252626b84d9138220244b7894891ff304447f8b5a92df120c87a84809293135c26a922712132a0424e88f690cf117c526481787d20efc5a5881710cd23fe22b92190ed5219e4338bcd1fd22f42433cbd10c8e48143be87790ef61c243cc87af1ebe05845758681053e2ec45c1883b17211d661df83e90826136c45f87570ef248143ac8bd090cb135c26c84d5243a291a3acc41309b622fc3ab8779240a1d9c22b8c1116b6136c45f87590e121e1c2358b2e8dc301ec26d84d7082247e437043e987d22fec1ea8c2887d3211c5ed8809181601ec4238bdb077e136c26b886707d21d5c3b3877908ae306423588651671219e2088c2290cb1b84611484787b630a240ec41b2409205e20d8bd08fc7136c26b84d9242a28fa3a8c0fb151d1b8626b84d5082247f235dc4d709aa2adc5618411242d1ae60a988fe8cbf1dec266462f8e121df21f3c6ab0b290efe61a8b6707ce2f841ee83be8b5b102c90143e7877e00ac2938b15185e3c941ec8bff1012303c901840f18490efe6178ad307ce2c241df85ad17c10efe1f38b090062149c617862f181e20245ff83bf04622dfa1dfc53509b61364029820b0ea20efa317c3e716120fb626d8949117d0f9e1f38be108461c4461783ed006a17446078c25081e25bc901460780761a121f3c3e7181e174601d80f10d090f9e26d84d70a9e102c1f38b630eb116c633785d10b62289a2e8c4d5144a136451084d714461ab427c45b189aa289426c8a2109ae288c0dd85d110ce233c31685b11451174626d8a1f09aa110451245b18d5613e22b5cec5221238d22a0d11112f509b63238680849b09341ed826c849b09341eb83d51981093665c8eca8453115425340e7855e28ca036c5271fae082a02cc44300da0edc222815d16d21a9c02c84eb087206fc0e081c30452195407385d10fd222c2073c22905b60dfc32a80e70b620c2a073c33306fe039c10182768453057432f851f0c6218d431780bf06160944126801d0bce17641998817045241da185c15d04ee1124565405988460162069c26904ed0166069830b00b201b41db844516d21a9c2758439037e070432a815d14f2179c23485d706fe08dc2a091f104ee361c24184490c0d016603683b7088a05745b486a7007e01cc1b284eb0bce016420e81bf085224248cc430b80da034c5b486a7088a101c320830b007e25dc2758f2d083a0704237807308d20d9453c85e700b2120c3f18309115e1b846098fcd10ca153c557915f07aa3442185c44513dd034e03683b7088a05745b486a701a6407432f851f0c6218d405f8ead1f6a0944007846f0fb2179c110830b115e13c64f180c081a7034c353844504ee047433f826f038613aa08ec6a70cbd034e1db844502ba1a9c13b8221039501b61db844502ba2da43538641103a110c21c8423083a198432c8fc1152209dc1108aa313da25dc06983c701a60884560829f046e0b340ae84070772207c011807501822b14036888f160a) (ReplayFast.packedGroup 6 0x44e019836104824804792874701a202dc41c8113161909061b080d1016e00cc26b84d518062ca40c184cb0ef21d2c41c8b5482cb135c26a89c9048200cc0b28275063e090426d84d5087626e2120c35f09aa09044d8435f86be136c26a843d13710d7e05b83b306be11441f7842486bf0594019831f89aa06c683789b081bf00cc337818303022fbc06f8b9482cb05940d8840701a202dc1d984d709aa4154212842d07de0c7c8ed89088363059406884d7036206ec33384d5034e41541ad8241149e05bc54c88e110da16c41cf874106ab1b6c344416589ae135426d8a670fba034405b83b308be11ca068c35502ca034401684d909aa11b41b084ab095a19f40e4904b203e291a1aac16501a200b426b84d506c2407c527416581a202dc01684d708da0d840b2843f087216c41aa88df1036294479f83ed063628321aac4d90b2e12ac096867306be29220b2c0d1005a0d8423684db09b20efc0968a3f02ca0d521dfc0d106c2136c26b8a41005a034480f4361816e00cc206841718050346120802d09ae135423680d106c20efc1f9842d244e1204241867d039212bc48443f3848200b423680d106c20efc26d84d514da3cfc50780b71462136c26a88eb06360fb633781b107b6142a1dfc4db09ae25bc216812d148229a42228873077e13ac0e088e912b6127453543bf8cde136c26b81bb0d5629ac31688e8825b13e433a812c86c302dc33784db09b20c7c1aa8a3f1492206c510908106be19cc3559093149648844c987a686bf136451084db147e19bc7e5922113260d721aac0b70cde136c26b84d9087229745308a2d2102285c1aa8fcb12820d7c1aec3db17290d5626c84db09ae29748408a170cde19cc35386ab21262994531894106c21e9a18fc4d709b213543ee8a4707de29ca068c24109b21354068831f02ca1f741f78a4682cb110c356835481a3090426d84d701a2110c21f86ad09f22902068c4d509b6034421d802d08da135c533908114320fd41f98f3f141e09d443a815d0b16090405b803305da14941d187490f2e3d640b28aab11d600f40378d371541059601684db09aa45042ee85e313f229bc0b28a7081a309d40ae802d08da090405b83b309b6135c26a8a43149e10bc21680d107f214144868e41105617a40e3824c86ab09d401984db09b210fc7e583fa863f136c26b84d909aa29cc21f8a5c85db211c05b4241816e00cc20c84171845037e1e880b7806602dc06f8407005a11bc20e846905da11641f6824085db135c26a8c03165247fc6004241a4021d5c3b38b0d0dc247ec608411396b61b845aa40df805a02dc297803309aa11a485980df022609044798f3f05da23145d442ed805a11bc1f083d5152a2acc40486ba848302dc016846f0a5e42cc089803301be11a417682411e7e0d541f08ac3152a0c7c5534355983e2ccc18f8ba885db02dc016846f0a5e42cc089803301be11a426b84d91f960fa482a8675090a0d7453a88ef1751044e01980b701be00b429783bb001e42cc234846f05da044c5b48fcb07d2069c82a867505b61214571835d1036100c0728c28822700b429783bb002242cc234846f04823cfc0bb83bf0cea19f427581bf0382120c19988090bce0b6c266811306aa1b843de8b1a877f3cfc01684810666202416d84cd02261b8454a8b2b077e2c5a120c4d906ba2b2460f8b3307ae3d145fa8241180d0d761f083d5152a2acc12086ba85db037c47980df016e00b429783bb0026003423482ed0cfa3ec41ae84af095607241fc882886bb135c26a890885db037c05b802d0a5e0eec009800f08d2135c26a84850902072448484af104a0f042e140df816e00b429783bb0026003c234846f0066135c26a835d04ea037c30a82ed08ae256c2679055149e253404d887c88af136426a89c281bf09d4016852f0bb217841dd801308d2136c26c8fbb167617e42bc8457087e2f2c4738a2d147e299443889f701be250222bc4d709b2135453987dd07f212aa1aec0b700660d7405b802d0a5e17642e985e10776004c00790b308d211bc01984d709aa1854176845712b6415426788411506293c53f8a01097a158c70044cf92b6072441e85c3123a209222bc4d909aa291c53d8a770ac630a41f08ace85db00b429785d90bc242cc23490751f7e07cc0df81c1090a115c256908105da20247b08eb886bb00b429785d90ba617841dd801308d23eec1ae8507099e091c83a8fbf03e61aac84681bf0bda115a267c507099e27f41fc88f90fb9133e01685c10cd6135c26a84ce86bb00b429785d90bc20eec009846908de170433584d709aa15e431086ab06ba133e5418a4f14fe28dc47b8a010ac6193a1aec4d909aa4204849883d0ab20d744a284cd03060282089c4d716522ecc5aa81131801133626b8b5b165e2ed40898c1088b3308c59c86e1181502de5ea80b717b504b6339883c816f2f44019802d09ae136426a841b016e1d9c3bc812d09962ec40bd8183163e11b416f8bcd08b20f8407f81c7155902de0198705016d115e26b84d91286206c04d887687f7250451f809b10e10fa60b787ec877f135c37e83d70eca2c8c3aa880916521044900412d89ae13540c3864d099d02de89a8b4a806700b40198ad7016e11bc573403380662b9c05bc3db15fd00ce01684db08d22bec57b91fb0eca1d540968af11e4e))) (q (q (ReplayFast.packedGroup 6 0x2e64d884c5136d01861ae89231161017e20e843680bb09d403080b90662017c354815d0b3208bc2f5805d0bb218541c085dd17b90176030805d04ea441405c82970662053c35486191f6617d47e08f1b171a11e202bcb7500ae097205cc061029e0174354827516763eec2fc87df01a600ec4f4406180c20174820844c80c3017402f82750afa10fc49b80b9017601045df81d480bb018402e816480c3044c02f85dd01a10176030823300b9018611a842300be044c2cc81890bd6107c13a815d00c106263548275010e09cc5c78793068e468c3ff80190bf202d4779416580ba08da089c423083e166429882730d5218649088ffd010e0d1c031c4710b6e3c72030c9970c5101762cc859b083e09d4139861f111a17840ae801700320184111805d044e23ec46c8629116e0ebc4cb405f8d5209d402f811300c617cc0b280410c322cec2ec82dd2046065c0ce8fbf0ed2113421a90f904b22f7c225406382ba17dc031416582ba2c2c23784fd0c32018e183806316e9044e02f81131616421c27e92111bd5044e2cc805f0d5209d40ae83ad0722059430c91c5022617842ee8381017644145ee8f79142606220b2c61508f1044e72c86a90b32017c13a87df060e1a2c30c85e102ca1aa413a805f0fbe0c1c30c85dd0bc202ec0c491051cb2044c2cc815d08963bcc1e08bdc875b2d0c2fc822f16750e4659d8ae5046d017e21d8eab04ea044c21d91f1046e176430a86a9029e0cc41398275022610ec21185990d161f941c880b3015a2a1c1d6805f116d0eb61c891911ec2425c5ef4391920e0e1c8c8437d86fa0f741ed8cdc86fb3b741f08cc286f7450c63643698c662752183c67d0bf22a32182cbfd0f7634e2181c72b02620b6c23a42ff8a7e0f0c40f802285f7015421b40b5a1ee0bb482180550169039e0a980e6859705546d14299882a2d4a14bc2d9215d0a36015919c84d700d43c387070dca1bfc3b182c705963cf425f8f4281db43dc01d91a3223203b4401425d80aa22da116c2bb0da10816043904c83eb047c1b480a083970b440478fc881d33d543e840d9803e0b442ec80d914aa18d408e8256803f195478785b505aa072c14c801921da447432b8655212e007c19980e904e208b2074c0e9046d072e45082d50b6a195c32a87810a7618141ae8205223a178c25488310a1a1fd407e8276822b3b6c12e40d981fa03ac08a408d8822106c669401f85aa007c06c837e803f0b5400f82910bb20ccc00f8291011a195c32a801906ca034e11b82730459023600f83410a5e0814008808d00b21074228865b105e0972046c0110775007e29785b5040a007c3f4801f0b6a0b5414c83410a5e447432b8655040a0d7430d8469060a37d4799841d011a1fcc13b401f8b6a0b5414c801f068214bc88e80d9040a0e441ae8469060e37d4799841d011a0ffc0eb843f03e9007e297801f05f60c1418180d2803f14bc32b86550b6a081400f81cb0a76180c1d88544839708142da852f067a195432b801f001e0d0413b893507ee0eea00fc819003d03660e5837b0b6a0df45c0829b003a03644f3829706ba0c1432b8655090e0efa06cc1cb0b6a0df41bd829b052e006400e86570caa036417f84870be209ac14685e306150a362da82051f1d09ae135828d147903662da81cb06fa0dec14b829b027e006400e83ad220a22dc1e9835d061e09a451e843b01b10f4e0e5837b0b6a0df414d801d052e04fc1d688b7079e08142f18df4879f098c12543ad839616d41be837b05360a5c09f83ad084a14bc0698305077f0d9411b43ad83960dec2da837d0536081414b813f003a2da42f180d31bea092c139845281a716d4102835d061e0e4406941cb8bc6072a146c57d01b1072e1df86a5075a072c8e390a683970efc35283ad0d7a2efc102901d03961f1c2ec8b69051a3cac86a90e6877f17641df81a71e2611b479f8b6911e50efe1df8423077e09dc05980ad203a081420f83cf04c609841e981971e2604440c884471206145a1e9c3bf04ee107c1e785b5040a0f4c122833d16d2179c2288663078213ea1e9d1c71e5611ca1e7c2770a3e16d41028fb90d7a2e6c2c2887e877f2da422943b1872209da00dc25500361122016c02d0f1d0e8e0168f2886c300b4338435f805a1e321aec6570caa1a2a18fc42308a50bb602b904283ab3f1412b41bb933a0c544c2416584ea044c33f86a91ef2112a068cb0b046a093205bc331065e2362019c86100de22aa016c0b700662b241ee802c816f0f6c0164033806603c405b802d07b62fd2016c0b7006600b406882f317810346068803302ca2ab4078c0f10225059606883e117a9044e02d91a280c7018c00c80410322065c49740df81f60f4a05bc3cf016e034601982f3005902de1ea8bd48067034405b803307b62cca019c165022604b4068816502260fa406f8443087202dc019866f09b613644a08a2d03aa2982089c16501be110c21c82ed022602dc019866f09b6135c3e18a2f14d206ec0eac18106b906ee05b803307461d2c3bc841909ae135426581d51709037e01980b705da10640b281bb087e110406f41bb81a202dc1d987e308e5037e01980b705da10640b28113089e10b40dd8033016e0bb420c81650b62034426c881b14920fa406f8938837716c426b81bb0cce1e0409688df141a21ac120c31b0761) (ReplayFast.packedGroup 6 0x75a225c6ed066511266238e3919b1111e2168424851710c469f414382860a2a1abc41306ad10be2938f58879f07ec22d40a9838202a200ec00f003905a60f881688117022c1e74421803e3b22146c0390519105e2118710881b29e489041d186421baa054c1d101510ffe14f911e879b1aac1e642bf85120c22153c2a7057e35321fec967004a0a9439343fb8e6628e21fcc34f10bd0fde1a7884c87eb3524001915084a3099412886310d150fce2fc869c829715d40f2814b0a161d041f7c3d50fb50fb60a98226863b0c1c1ce843f04e6162c183889d136a26ac06f899d12be044c06383270f5615dc3a087390db63e2c12f8211046e01a47a043078c3e14bc23784690bc2421c85983bb001e004c1f6861f0bb217047dd83ef0cea0c1c18e8f3f091d0c1e113848f12b620f441584bd018214f41838ca087df18842fc848e87db187c23790870bc23efc19c80c1063a29e44f1401d803a021c41a4325807608146108325021d0c7618e84770ab50f4e455849d13b50f0e11a8636877f458c2bf85830c510eb6893838680bf0574228805f08a50a862fd851884d7269413a885081bf26cc13a885280fb1a543e28836802f08d407d80170c3e11bc01680a102aa01f44bb8f4f06720d948cc904f0a5e2c2c0d382a106c2060c440407d877e005c30f84691f7614bc859841d095611bc58581a7005a02842ec845116762b940aa88c9209d005e1e1807f007e01f4235805b002e24ec450407d807e037c03e803f077614bc1d8407d8846069c01f83bf076214bc234807d014209ac1d6882280fb01fc49d801700f90eb605082a1034e09ac0c183ac878703ec891407d80fe12244148481121a070433e901d15c601f417043bf878642cc29783bf08d642cc29780fb046a25dc176861f090622821e1c41d07860bec21e91228787161c2be80fb04ed0f062938420877f08d41d8410f80fe3dec0438191032e2ba401187e704c6043a1d8c2e91786187c48743ad87aa3ada150cd291a1a33dc29083ad08de11a405082a11a4a055461843ad9a5234343088d2d0c3e2a5c69483ad075f0f8461f43ad8b820ba401e8d2907aa037c69043918c8e127c26443618142469415d82a51b890bee02d82fa80bf1a8402f434f813603021a3c01d04860a6a0c9c1930332075a183c153060d069601c90a2834700dc01a9112817b0d6c0d281a30082240c0988087017a3d82183c8cf11ca139c46f42f591ea122c48042ef9536069a14bd13912d109fe353912684d70d3c13f4259858e08b412c425da19a1e1a0bfc687226905f60728efc829b31840c28cd882470b041618966820700d416090ee8203024c31d8ad481570b4c8874083857a24c202bc0ab010e020c55f40518d9e1b940c1841b1511013e06280e11f36404a016c02d009e33d4027803f0846421c30f814d122203ec02b90bc809f013c0288423210e11d2028c04f044e00b468d8ab91a2e345413582590a5e42cc203841d1a26014437f912480a3128414b404f844e00b42348259058e013c08087050f3a014468b864719f613ba028c469009e0404211861f00a10406163803504190146163852b01f600fc381879700a23a7c68c864721f238943e8868501c9014638086b30e0a1e743058b3709de13d4320854b20c626d2027cd1b1d4a0f544c48e8e805b089c028846904b2048c163852b012e03ec118817d0f0e1bfc38387050e021c2c372879d0d66040c12e818302fe453c5d28e0f21d614dc59b82ef09de152c08085a10b3e190c2c6802d06c2013c39282f5043509764c7841b1d3e25dc1ea8e8a82fb3a941ea89771d1d048e07d8ddf12ee2aba028c0fb044e014420390b30a5e09640918de108363772091c12304ba3a72091c407216613fc20d83071d350146113802f012e08c409184750a5e42cc20e8347110a25540c1817d02fe453c0fc85270752041c5d28e0f1d2614dc892854f00f61bfc38e86af0f12163c2c6804f00a216ac2d3802c868f14bc859841d007e00bc07d8231217a25dc0248347074e153c03d83571bb637746dc8107156207ec35a43578a4e1a321a3ce9507aa3a22183c5a3020e148c01782c70f0e2bd437f87070e06060c79287630d9e1e5c87b845d154a127c4484123844e3a74091825d04b1048e1138e9d020e00bc29790b31d4210740c18e9709420ff436f87750246126426542979e4a253c793847b08fa109c5be8d1084bb3a841358de084b3096448c866105720ba44bf425984b2329c1138ea31bc600d47548aa9007e03ec1188e11224a1bfc383870b0d9e097474c88090d0a3a4468e8ed31642060c12a90a5086238a212ecea91552378c07d80ed04b9021607b808484bb34740c184110d1909661f08ea6844f360412c8ce7044e35ec20b825c844f09641138ce684b3360412c8d7b1b0a105412ec8b51a9d09666c084231b0609246bf908712ce3614207861f0c1626d2124c089084608ce0218622844f3614113841d1afe360406a8d4e844f360c6a787ef0a362b8437f87070e063c943678797154a35fc40483d51af9078e1a08fb5010e394c28783cf0536447448d8011027e21243c24189831208b450a418998d24244627407d8a1e07240e8833f00fa09241ab4165937a227c193899e822707a40f1889a81a70c5444b40d181a2176435183131f821872068c7d301f1)) (q (ReplayFast.packedGroup 6 0x3d82054c4990ed9027e07d800d0186101c07b87cb11a6093204ec07f0bf2412c22f80a921020e0204acecf0b2101fe06180118ede095a006c00d01b2108c07d801100fe027423782db02921f041a940118022003407d8423012a311c1f08d44812b02540088149001a108c20e80fb013e0a542f085d90212165c7b08383075e34a2084c00d0846030c07d88c9065a12640a98929070e30fa04ac0d901f6025406c80fb013a003421181ef0292178408440118186004479d41098bb2068204fc0d901f60252008c0d901f6004404ac46f013900460a4800d01b203ec008842320aa04244ad4011829200341dc80d9083a030c14a846f0c2a11a42f085d9002202547c48175122902567c8809f030e060c2cb88428023052414a85d90ba6178423480d90c2e1854006846f0b820edc1dc83130022108c20e843d018609d40e5809511a23e4434a836d225e145439d87ad106e194431288b10956006c53388f714fe052c4ef409581b602520e5c149052a17642e985e108d2036430b8615001a11bc1dc80110846107421e80c301b60bd404acf31244e456442080950a76248c1a88de71c8a1dcc75d414988ce0032084c4690139034624c889a80e310f408480c31e750046006843d018601c41898011050a3fb48c7401180e20c4c0068423087a03ec30f846f01a2004400680710626187c23780fb087a108c0688fbb083a030c2378d0708d212ac4648b0481a30c4c8aa8fbb01a21a8c1c48f7f1022204c18b8d3b111e07cc0c18da4813f3e4417a88c9098a12fc2498a7280e30034211841d080e03ec0a482cb001a108c07d80711a920f846254071801a108c23780fb1e06107420380db00e2337463b888f18c2334c8d9807b190e027c07580fd0d9e072c38390c7192901c6006842308de03ec781841d087a101c499807100f60f8477a407181b6054c03886c30d96027c0c18b0480e301c4025804d07c2385c8f88ee8859711bc06d8ca51d2e346c750822700f6009c0c1809f0d9a1b2437186c105962004038414981f6027465283e11d4902be85d8e068133123453e85c8802b104c6674013913a047c06040118bc20bba006c0d901320a5484384690a5e11bc2f085d907760034008801305de030c22683bf0c2e22c431285d90c2a170407d80af03920524913891d002a10b4259863d097a0d747b08ec107c232c20a4c32f029102be06181e70626256c48380c30726123c46882f5015e3e4214ac56701b102be06182750ac61454057409981b203ec04e809908d23cfc06188f28133036406180fb013a0ccc84382db05ba11a42f3830308fe237404c41f39dfa0f6477340d981f609c411b80c301b22224234861f04ad03660618f3b1fbe095a061c0fb088a110407b827101860a540f98307060a08dc3c0812d161e0362183c0c3088247c458842958186110422280fb064a1aac1838294864b111414dc89d093a26d214ac247049a3eec40940c3818607ce0f990751141036606c841108361e4466940d9960a05f420983e1199d030e07d809d01ee111406180d905ba0b6c8ad81a708fe16e476283e11969036606180fb013a0c4c07b81f30882111419987811e7e39c40a3860508aa16cc23480d9023230ac14d86c501d6412c3e588070d1d0a1e07291308217042c14340ef81de0c92047c2c32385022e08888c706820664045808f0529120e2a88538842f14dc10b448185b20dba23fc275032e1274288889c88fb15240cb4477a3ba11fc7b94471874e433a22ec7d71bc1116e15d82a31ae90d36132834c88b315743f94317862e2484440831b123d0c5e18b8887062a220a18bc321062e24aa22bc28518a511260d384f0885301fc2bd41a38346354a1fecc57055e322a1fbd11500350d7616d835d07050fce51d80ce87cf0b3c4f0439391a21efc17ac2f50932232a1c5c04b0ae10dbe00e87fc86c72f2486c919086b30e1c0f881a086a30d8c31a890683431fac0d0420581de0812196cc3707c233b2193c01d1ef50bee19486f72112367a0e3c36520862a4c0e3407380e60bec228428985123c041ea8eed054f03ec4bb42899e020f6c77042298a4e46f2112c29f1c9507b60018d4883b70ddc32e828922ca0894784863d0659074645381d1092627120e8c8a706de07447df81da83a303040e889d9134a25e4114898b063614544e882a71fc61cec3d687410e6e1bcc25f81ed094e37342e084550fa908a60e889d9018226947f187410e6e051c19389d7072608a2193c1d113b203044d2849b064e27440968f3f21ae272a153c12d139508a679f82291395074606081d103b626944bd85db0d460a9c4e883f30b2a272c1899010854f25ec2ed833107cd076e24e89d683a307444e880c1134a0c841c584b913960fcc8b041d18182076c8ad89a510ba0c842c9839900de1d040e886db207109f61fb897283af1c9c1fe82bd054d05d62348174832f09f44da419186b21834214410f89c2112200ec22f0039033630582c30b7d007607b819d00fe06440cb8041026203347df84eb179619dc13b801d03ad033609880f7033a06440cb80cd04ee043c76d8450819b16641a8804100ba03dc342843b019a10dc37a88f308fe43521a8c05d0666067403f844d08ae463a0ebc33306a2075a22bc0ad1205043e0208685010e043c1318b9d001610dc22841d78b76) (ReplayFast.packedGroup 6 0x27b2185c00d061506c600681b081930034064417182ba05c21b9c00d1b0d0d96006904284cf0034133436382ba286a1b0c00d0fed0d7600683a086a70034880435182ba2a421a3c00d12a50cfe0ae8d78867b05746e9417382ba05ca196c00d20dd0c960068d1e864705744cd4321801a26ea18fc15d0c710c560ae893a86130574386430782ba1e82071c15d01c50c0e0ae862885eb05742dd42ef82ba47b2165c15d0a190aae0ae84b4817f057405f429782ba0cfa14ac00d08a1008e0ae8022850f0034430427b801a213213bc00d10b509d6006883e84e30034428426b801a217a12fc15d06790966006884a84a7003442a4229801a218a10cc00d10dd083e006886883e7003442c41ef801a215a0f3c00d089d0766006885282bb00340ae41d3920e05920e7c1531871072e1a38250835f340420d88ec8343304c22d845c831711bc016417f8aaa101421c88c082cb32d40a7c165187e32c4014814f19521a0c2378cb70c1611ac65785a318d62c9490c87b0829f31ac0b28029029e1c1c3a68c3f035e32c20bac087171d05960b28c6b02ea02841638cb702fe421c8c84175801a05fc0b2829f196a05d4020836f0d0a32c464c8cad081e0c8a0bfc423232105960c5817f02ea00a400680bb03161f7c0b28eb90a66151c1e489db136a10fc4e9875d134d062e63584070846430c65441658b1632d40148c6b0a42062c63f855104122a7438086b30a9605948438bae82cb0594654418b9d72003465a8c6b171a24146548cad0816430a0bfc17f19620bcc6548cb5201231aa0bfccb502ea00a465b86610c16065a0bac02900ba00341ea8cab23222c2c18f8423008614bc9078fbf16ea08620b7c00d13dd059620a8cb082c709540a8c00d04ed053e290907b202a30fa0a4c46f232102ee0a4827500ba02ec5b482568297205479a844d08ea13f48ee8936829301742218256827708d407d410980ba095a07ec0fb046d03de006845281d305b43f64017802e032e635808187c200a60408109005102060508029012e208c45e4029801a34a40148397232200346948607005100de00e8692805300a473a8ec5001a00dc7588017084632cc6f4852700560204050801d08de408c763829f059e083c72387051d821e741364081806e3ac400b84231d8a0394659803982a6227201bc03701fa37a201bc037014200a473a8ec501ca03dc01c40379d8238b476280e51d7a2edc01b83b50e8e1d2479287970aa62dcc25284a31e460204292854f16ae094c2f787b30ae619140658f1f07461e943cf875f1f161ca47fa825f20f216a41e7402981d23b140148eb1082a3b02074c0291d6203a40a480a0820f01ec08386b5156100a676280e90142005c659815100520c4c6f483b1057614bc5088b0b1d821c1c0288d2881d30c4c0a58cb31bd200ac762852704161c143ce8ec101d23ac42378ec717860af409d40e981d237a20a5c017025e03c45e44149839e37a20a1c153014104be6948109823637a47628109025e005c4048e61196504be2968eb0821344d438187970e0e1b3c37f8f250a4e00c475e80e501aa01ec2a78a8b16d622fc52b856d23ea07740b1857303161bc478f40fd9d8a00345c68eb101d3402476040399d8a3b040068ec70c8e03f46f4874f00721c240748e2d02121e1c05041099ef603bc00e8cb30ade39d207ec8391bd103a607483b481f7034412b80d104f63cea06fc49313590346221843f01be42cc7b2852f0c3e0344235896f1141034622180df216609d487b852f0c3e1ab47e5803f005a03e414280d10285037e3568fcb021209cc11880fb01fa110c13a910301be10fc87b8b8f0496141c27f90d90a2628e41428149025e0d04041830904fa0bb4172412f81be09d487b824b050a04bc0a4c65d01f104be142842121f5042613980fb01fa110c13a910301be10fc356814f0c4209ec572810903e243dc505836522f60e6c40340fd80d210fc22180df04ea440c35680fd0c42187c2ee8ffc81fb09d407e82870c220f544b489bd134e0eac42f40fd8c2626d47f687811f0503ee07d814f04ea1ab422180fd2206037c7e58109909e144c1a7903481f709d4356843f07c609cc06f8fcb01920a5c0b280fb1e09037e221843f04ea01a48818e8d00b60f3406f80fda1ee3ef206fc58b227a26ac4ce80df03b226d207dc04f1b2e472a06ec26b135203740f58783200d03de16e836e81d703bc7bd801d046d036e16a88b881b314bc21040d19f82386a061c4c71a8d02e610e85fe80430084054d18907be2e8a04fc36103a6089c16082ab1b85027612c8226812314ac114407fa11646b2006c00d01863cec1b9825680e310348e4400d801a0c4c04f807f0122027444e8895062a01c444b409d80fe00340488313013e44fc190807112e5024606180d11345003603f8091120e030c00680c1134626a426280a8801b003404e80f7084a0f8c061809103ce01fc48383990e821d7c04e843d018202e44dc901304e2259205cc51506d1027603f8091120e030c04f80c101723d9a048c09101b2027c061839d136e26c47b3848f096e02744d7409181fa03dc03f81a101ee0034212843d01b2003406d908302de0244283836281b7030c37c80eb01ee027c03f800d01f6036c3f0812f1e760cfc03a905106fa05fc1bd40d981fa03dc03f835b1a7a)))) (q (q (ReplayFast.packedGroup 6 0x14c04980e500ee2034126407780ee014c12481ec812701dc07d82371d4a33746a4837d07ae421c79a8ee91e02187c8368e0309fa01941e591f1086a069415e897d168a051c09888b705d101de07d823700a6025c03b8cdd06fa0f5c774880d023d01de029841b01f6025c03b806700f30f5c66b407780a6039407d8237101a2eaa029c0fb063a08dc139899d12be014c0ec82110b1647c44d58ccb228a472c2bb854f17b20e3a029c43f069500be0c086e50d9e41c4090400983021c7c004830c800b00b46ea808f1d060a04002802f00ee343c09982311c1a024c1138079006a09540d5805301e239ea049c13301de388426e80d080f303ec0a84077805e023c0168f0d1d0a39f42a780051baa0a047418231202a0d5c38e893f1c1a1bfc0ee85370e163c9445f842b1e8201e47d78b20805f00b404785d1005e388403b809303460542049c5d118a501e61d280310462405470686ff00a60f3c791870b03fa086c2ce89f101fe0bac4f240779d0a15442e88d0f00f2375412a872f047d00be016808f0ba2343c0028af91cd63a04629818700ed0016016808f1d0a37541408e831c7603842e88d0f0062024c01e8227055e3d7c38386cf005e388441984311c1a095429b81ab000a3a046298f4a805f37542e88d0f1d0a38ec049803d044e0abc7af87070d9e00ba049c5d11a1e38ec7428dd505023a0c09486ff0e0e1c0c3cb816302661b3c2e88d0f01c6089c0498e21005f00bc74040938ba2343c01888330862024c7068255035601245fc802281c71c642e88d0f01c609542188e210aa2042c1d48c1a821739fc2368e870f9a3a02071c0311f4e38844198d370126383419a81ab021601240718e7e82c738ec6ea829f05520abc73581c7044d04a60bf8e8481c300b471d808f1baa0a0473e80e11a1e04a47108163041600d41138209053e0aa43fd8e6a82c71bfc04780fb1e46058c3d941299c76375414080ef040a089c0bd80fb02a200d408282af04aa098409440e1805a3a1473e854f074e38ec6ea82811d0607e45d080311e1a01ec0bf86ff0e0e1c0c79286cf0f2e22fc0be80a515163d742b680c70c4e0774070858f0b1a10ac369835f0a6a16a43c4417fa26a3752099c53704623832068ce6b1d0a3a043268dd51cfa10241d381031e5e1c3c7b182270f360cd42ce86bd0e1208941944077805a3a143268dd500620a0474190151d9a1c1c38287030d9e1cd43cb80a5111601dc2c7815f06ea0dc4160892d05520cd411386bd1c7502360f380d1089900b6047802d0462023420e880911ae42cc23584ff0806100407d908106b90236047818b046200b4099808d1bbe378c6ee8db91bb207ec29b81b31fa10236047802d0266105c0c5823103f2023468c8cff1a3a344c68b8537036611ac68a408d811e00b40998417035e062c88b91350dfe3c940bf8e9f04963a4c1e083d506ae24fc04688be82ff44d438187970e0a1e7406a8a9f1d32191c1784173853e4662099c08f1d4a0a9c1ea8e8e811f32946348173193605fc61e8423008620846508173193605fc61e80430846328c2938ca716a2182c04781650b9e06244b68133193d05fe0bf8ca2805f106c01741f588462d820bfc17f193e0354650417f82e6326c40483d5193905f6209893c805f060c01790a482e732941d98c6919364024650408d83ba10aa00ac3e1002a311c622840f1895005604680151609047e07281ed02fa104477a40df8bee188203ec06f113901c6355817b0b26077c14f8071070e07d483a8b010382037c2e0846d08de047c4ad807d0cfa0eba06fc17b053e01c41c386ab01be187431b85fb072d047e83a81bf08ca06e40e1846d0bba12bc31d8fbb0616162c1df407d82f62c040dc8a3502fe10944d789b7077601f206fc17b053e01c41c381f5023e164c064831307321d0437980df076a0eec6e640df82f6164c14f8071070e07d483a81bf09be04b423280df08720e4c1e3832f221e323206fcb010372137c1c38173146a037a0b9c46b008a3ecc0b943bf825a0744221843f01be20942358a34876b05ec14f83870b260ed21ddc17b097e0e4c0198164876b07cc11a806f02c90a1e8e4828687630a5407b841d0cc50576133815c875f0ebc5e4805b23210ebe5468bc887570fcc1f34117803e045a1c9c03d0725076e19781da87470b640e343a1803a2fb2144c28919c1018630a806087370d6c33d4051805e01421cbc29f1ee10976163825c85670acc34c437783e2201a146cfbf09bd09468358cfa849743ac308860f1dfd08ce1c489b4802f005c6f2421784a2092a0d2c2731679068e2c58e851c4237547fd8d0e825304a456c86df1b7a37546f88dc70e16085a0cac3db01ca430a0a5c1a5051a068a09ec14b02a2134c5a28195003a079c1a980d7027a2a1445b8233085a12c423b847284672d140a5815103ce0d4c07b822f1ff20ddc1a08fbf089622820a5c14b00ba02ec11a8b45003a2f2c226824d086a22dc23c82db1f9e4774239414b8b322d1400e819b04662f2c843814a806f03945a48cdc801b003401b4327801a0c9a0aec00d157d02e60ae80b881d700340754393801a40da0e3c00d038d01ce0068072871300341fc405f801a017a05ec15d017909f6006827c85ff057417f40b5801a02d2076c00d01d900ce006803285db0034176438382ba) (q (ReplayFast.packedGroup 6 0x38e001819680e7000c03940e18006074202fc00300bd015e001805681bb000c2a040d180060c2a064c0030f91031600183728177000c13340b780060d82052c00306b9026e0018352812f000c0a8409380060a5203ec00303cd01ee00180f680f3000c52c4077817e01c62af825e80d70aa4012405d8dfe13cc824405387be00a2027c20306fd01361ad807880730ab40b2402788462d1200ad01906f2449a001c13b002a09cc001803904b2094c013823704223e1c1f78716804f0c4c00a803904a609cc12c804d04ea009c0f2844303b2013c13587ab09221d040f7875f201e04b40f9404f866209ec0388fbf018100e6026801504e600e44b080c7009e0c4c449849d00de25a45e287c112d5013e001804f07c2023a027c015046e47c41398039009a013c44984930636258c4ac82470289013e1398039000618444b44039809a07a400a827300060d1c01c804f20521b5c36986d90e463e2c39f8053062608dc108838f04b619943368239073e017430889bc80bb0d6c00a87c1137e26547f1836b018225d45ef81db113e09e417c898680a72f143f889bf0f8226f2027c3e1000500e600183e10aee00541a3804d03d209cc814804f071e1b4c36c82111f161cfc11b8f85062608e47c08bc504761fc41cc835b0072110c02989b70d360f9402e839b139d014e3e08213136a0f944e6403980722752026c01504e6000c4cf895d04e201344ce8443134607ac1f090290da61d6c1ea8ff4809b09c4139895d002a267c0268113113601bc027841308223362026c015080e11342cd8fcb009a26a400a8407089a09c4139895d133e000c5a280c901823e340f086d30daa26847c5875b0dde3e1c7c28ff5031a084411c83bd07b2264411b839b1a76053c31f81791c25013600a8407089a09c4139895d133e02ec5b480c9069e3e34369875b1fea0ef41824015802a10fc1b480398f82095a00ac43b087e0d2c001803902760054026835b0c8210ec21f827300a6130413b89a312ca031434a91cf0e820d5452f40538276000c1f083d5198d013601c8641087610fc001858b009a030426380531a4e0db464483e101b9014e06081b11fe60c92026c039087e04ec78881d5000600562168014807310fc084402784ee126413a4007870e074a001c0030876001c07e91f1046206f400380fb004e33740038237000610ec8f88b48804f009c00184070b16153c54e858b0006101c0038027009a00a4478852700720aec15e8f5d0f361c2450480531a9633b42378d3480a70aec00180530846367a029c29f033a02ec1c340398a9e149c7ae8bd900721e6a026c54f0a4e3d745ec8a9d0f360ad401cc70914120012013c003004e3bd420e802700ee3b72013c003080e162c013804d083e00e421785510f361c743848a091a6900e68188003080e22d471740279de2000c2038027116a3b42013c0271b52000c203858b084611bc69f89511ded009e0038e950a4e000c203858b057600d460b8a9d0e2a1c1c2a68e310d9e000c20381751a7e060c0528075171d001e00180530846162c0018407004e00e403e88f11dfa00c4029806b09da02442378db303062dac3638f251562001a035c58b0006101c013803900fa23c477e807b0062014c49f868d030e060c0148db3074611ac66e8efb00d61adc732859b0b320eaa03ec027007200c40298003080e162c03e8ef11dea0cec89a871d1dee1c1c2a6855108de1b3c71882731b52093c0c190b480fb014c026c41d000500e600184070071009e67c809b004e014c00184070b16380c6ff843b083a37ec2a7804d00fa451c70286470aca1e547928ab11bfa11ac4168916809b01340258df723e236fa03ec07d045e36fa03ec00300a611bc6ac8e03083a37ec2a783a71bfe009c0fd810708d237f2029c23501ea01f40298a05012600a404b879b0e12282411a837a813708d463a40978006101c2c58f590ad2222c2a681751c65024e03e8003080e22d4029848100fa03cc6ff8003080e162c14c8fa50a9a05d46e0407d80a637c476e8a0500fa1e6c38486bf224a0a7c1b78d9e80fb3b745028003080e162c7ac8f5d1c5e40c476840538006109413984310006101c01c8053046a0dec03bc9f30005014e00184070b163b747178ffb1be100e611a82730b1635246248cf917b215442a7828b1a09001e2348efa8007000c5a28077000e0c941fa4007800e000c5a2807704e6039406480c100a60c4c01c807d07ea1d8404d87430f9e0e64897838906b60a1a03ec43f07c60fd404d82592026094a01cc003168a001c03b80e5018200e4029844d085a01f43fc832d03da34ba03ec35b04ae0cc403cd1c9120d01de1a5843f000603044ce81df168a09cc01c80070b1607644af89ab00fa31d402788f11891000e01c8007179611341a580e5085a0934124800300ce106c03c4039846a014a003c053046a3374003837d007222740378153093a124c6d98219041e11bc9074039800e3374029837d0b32166c01b8ef50072352402e839c80733374701802b045e385c025807b007236cc2358efb160a1adc73282cf022202dc86a400799ba001c1be803787ae2024774400799ba014c01b837d00ee001c4998f77023e13f400e8fe080ef421c08f400782a6380c7808091058e1e1c00387070dca04940bd809b24263522029c0fb046e) (ReplayFast.packedGroup 6 0x11e416a80db007608dc02385b5223a425c8cf82230522008c126880d20fa47c2031c03b046e007c16a83870176031407f405b8fda0e1a02bcf9f011e055462b4055858e2aea01ec35904ad00ee01e80b5046a00ec05f806900aa02941138005058200a41e880f11cd90156076803d80ae00ec02a803d05da08d405f88d7217a071c02d88a10f0245b418a846d07fd015602b803b007a08c411a90bd00e6455402a826f012d015e11a803b017e01a402b803f046200b415182bb045a0294410806301b2068406e8ce501aa10746b74063807602fc034802d045a0aec151803f17f2235c15382a1233202341ea8d6c80af015c01d80f900d2001475988b480af00ec05f8057014a112202bc231010a176401d80bf012e0e041c380b9117235a4031805701d206ec223808881733b6c07440ad885a01f2053c3f1060501ce1b2805b007a187c8aa828d0bba174c2f58fb700e5018e5fc803b017e029c35583390c42033c031405780d2015a042c03b017e01a411680851d660012042c03b017e01a404240a5856a041a046c71b1f99022639980be810b22d411680048077021401d80a5046a11bc30f8069005a0a9c11882ed01120232052c235010a00ec1b2871105da016c7a78231046a0a6c046808918a50216118823500d20294042802c814b00ec1b28055016a0bb41188235080e0a7c03491410ede430c2128005012e0a1422c80b8807708d401d4089850a0afc052403b807601a40168231010b02147a78284810b235c01f902d0542228201dc03b010a3d3c4ab829b08ae025c7a7829b0462255c007807d1db602241f487c30f95022603e8edb1c36022432e85cb1a6e348a044c07d1db60e141a082450bd20cf2042cf4f080e0a7c1188085050a40b4450408580d2021201dc07b012e00ec15380f2810b430c002403b84ae235c5fc8231010a00ec5f180ed0402016c174812b012e17544fa83f7015902162f0823105d204041e18093012e045406b8af9088e10da02bc8b5000901065a2804105920214044805682b3209c05f41519e9e02fa0a7c6ab06623efc1d6414581c2226c0a28274828f05641f64145a39a227a02fc04500bd04ee048820a826745b412f412b8256030a04ec22d013904b6062828481670bf4166813d07020e1c04b8291016604dc45b412b915a027a094d1791135048629b847081b7007c06d411f884604f2009c013011d047620d816080c30994030411798b60f7c6d4406395ca018a089c5e1017d042e58c83e11fdd0206040816482130b8c72180be81f703ec04940e981d2024a083c2bb0141027e170809f017d040617281d7017d03fe0cd8fc881ef003c1c340f5812a227206ec0dd054a0aec6e540dd9ae20a8c6ab40cfa3322112061c2b905d202fa04ac0e101ba025400788a4812b033c061809504ea03040da88aa819f03742b188a5001e22aa061c407012a2d1413a834f01ba221c46a800f0186236a04ac0dd114a02547df88a8812b182406e88a5001e22ac2b180cf017e003c455889b06d60252067c0f50c120374452800f1156158c13a889b022602547a980cf01923e72067c313019e0a1204ac09504e903d630480dd114a003c455856304ea0d6c04ac89b0226032404a40dd880e03da067c0c50cb9031e00e819d05c502fe4b880f512fa242c7df80e104f6031c05f91cd12e902fe06780c7017e03d44be827b01c20db4492849709260c5c19b80fe819f031c070827b1216003c45981cd2399031e06780dc817f0374485800f017e10e44fd40bf84f6038407a897d1216003c45d80bf00de1a7c0f480c7239a124c215824113fe0ef43c081c481bb0404485800f120e0e1c06e827d168a34aa080c0f5017e25f207fc27b13ee085449340f5893a2252067c439121502fe7df890a814f101c03d406387f63a3202ccf1322c6033a027cc3718b6104c630401387ba3a0a007c013001e025c15580590d4e2da480081bf0386018c027811d203218c4095404f8bc617642f3865506fe091418488a08027003c2f185d70bb2179c3538b6900fa0b2c27581bf0382070c04b806304c2004c199804f012e098400785d70bb2179c353901d2032072c36e4013812e003c2eb85e300fa0b2c2f386a709d606fc0e1806304c207045b48b450bb2004c80e9019014e085c4578b0109e1004e35384eb0386003c2eb85e305962da45a285d90bce195400f837f21f609144578323061214ec21b810108da11a41138c5300261252031c00f0bc6179c5b4858520a602fc08b8191023900561108096801f1a9c5b48015001e1f0403e86590c6a189404d823901822ad40708557113212744cc4015801e01f43538b69224e13ac0e086590c6a3f0483f801500c60314187406380c611ac24288a080c7260c23a40158d4e2da48938fa11f82059c2f2835109d6018c0e08300801f016423c866101fe2da400780590d4e196400a8531070618c40958351046203d207fcb6905b209fa007c661087247c402c8b6901fe003c46b84791582203a07fc43900b21a9c5b484790372230a03cc7ab236201e2056c5df0baa17ac12f40879ed63dba01ac647006a097427b806c80e31934325828880af025c04380ad00ae0e141c3831f068a0a3c00d807081fb095404b40fb888e01ea07bc4e500f5000e001816e81eb000c0ae40f380060ec2077c00308f9))) (q (q (ReplayFast.packedGroup 6 0xec0b282b5011d007600c803b046e00740038097018a244c01688af202d00b63ec8fbb2195007e01482b5055238fa00ec0bf000e006400e808d08de001c04189c6803b006405f800700760f8404788cd05460aec2378c50803302fc00c801f005a0dbc00e402d817e001c1f0836f1301007e00c801f017e12040168019027a101c240801f007202fc00388b51a6500e600c809704aa007c240822f017e00ec0a5800707be0e2c5034019803e00641178039140a00ec1be824d20a2405437f8045009614b4660404b81f61d8c003803b07b6322c63d8cbf0a6e035465d846d197a0ea42d786fd166a127c3e18c80808b281401d9051202a1bfc126837d07c20f7470a804b000e393c3b1803b02ae3b5c06a8ed1085a11b476a81ff212a1bf403a847b093e263201cc039017e00b602283db00590116003803b07f900e605f800707ba0f84699401f803200e408f8019003e00e623780bf000e2db41f0801c803f006401c8097003e018412b40398032007c04d8092805b001c01d8f16803f11bc02c401d800e00ec0b282c10552314200cc019003a0dbc05f800700760a0a00ec0bf003200ec0ab813b0dfe1c1c3818f250d9e1e5c01680bf0076055c09d87070ef6007c01d837d11fa101c00384250d6200743e184e5072100b601d81570122001c64688fd06fa414403e8aa5056210b472d83e1191d007e05f803b11fa0ac4828837d02ae04ec383874d0e061e5c00386b10df62bac70e401d800e00ec07d8c8c803302fc00c801d06de016a00ec007007612040854019817e007c003803b0032007409783e10071007e00382c300d50076003822f0032007c1c08045003a066404b802d1f66458c197814f2196090c13182450326202c5f8838d00bd00b61c0801903320114003844b066600b427588f2805b19d433b824306c5007e04b800f0f82112c479401d826a0e1c08687c11f821b7200cc0bf000e015401d87a312ce0ac46728d55101235bc06a8d70800f006400382f30076007c0168237018a030c00c8007003a02fc26183ff0a1e16f43a29057053900b600f8019000e007402d84230741007e00c8007003a02fc00f87710139007e0038097003200740f18043045e0dbc00f80b31f4220d408c8474803f001c00e836f21e1001e00e802d003200ec23780bf003e0294003822705820202003c01f003a00b400c846f017e069c0038029058236b467690ad0181001e016801f003a015c00c846f034e00ec1f0800680af0064016801d08d2003c2ec90d4803f006400e802d08de16d400f846901b221041ac8f3a805b015c00c802d0122007401d822f00b60114088846b201601cc175832f1e7e04d40bd8063010a00a466f8eff1a963864780864d0056106c80a805d00d90216048803b07c205941448c4d19b6193480a841b01321c1c27284d080c7007402b806280e7006402d803b06223c5481f8501066a018c039802919be3bfc6a58f01030e00ac20d80d50e263bdc71b841d15a901fe01d8289189a336c06a8cd480e7016c7bb83e100760a246268cdb01aa107466a4063807602fc161808080b702fc01d81230101015e016801d003208bc04b8057008a04440458137106a19dc8b18fa1075a0e040cc83430665015e016801d00ae0cbc02c825680af00b400e918500ae026c049800f00b50166007835880af0d04300405384563bd2016c019005a030c022801d017e00ec11b80971226087410f84c307fe05c4862402d8032007405f809d008a187c01d8237012e031405b8255122602ac81f88af15d2167419a802d00ea00ac09d86ff0e0a3c8c3ce823d1c52388c7138e250c162c9200ec01d0032014c02b8059059e0cc4021825703e22efc211832080b3006400e805300ae025c01d82371226088409880b704920ba421485b50a5e07c412f899704ad015e02980270031014e00e8053059e069c00e805300760cc40608257156a003c1e9836d0101014e00e872b003a1dbc01d82370182014c16b812d13c5014e00c801d01861dbc01d8237201604b40168919006500f60a18164803b0064166803b046e0b54169835b04f2187c00e802d044e054c45480e10422031444d889700fe2eb200ec03b0c3e04b411b4019803a015c01e8019066647240298f1300b21aac01d804706d1014e00c8057007a025c00e8333035202fc02985b50c2e18548768485069a02fc01d87210a05007601e832f00ae0bf405f8a05003200ec12b800f23220df41608f611e9201cc00e8f0706ed015e01e82d1059e11e2023d19111fa19241be403d812e006401d8237043a00f40318f13008d00f601e82d7012e00ec11b821d0076209c1429016807b006401e80c3007608dc126880d053e0bec38386e5007628141be807300ae226c09285e10bce0db41e94057853e00ec0ca805680e700ec126814b04161c1c3a680731b3e0f8462b4073807622d489b8407015a045a029c03b02461624029816480c700ec05f80a5011e089c16080531cd500f601d919080330064169803d1e263faa01ec03d065e0bf400c82d3012e095c007838705ea064a01ec01900c600ec01e823680c700641698047817e00ec47e82bd202d00f60628f128033011c23c801f05aa00640599096803311e416a801f007a011c23c85b505aa00ec197861702ee1ee45018019151a0932023c47900c6) (ReplayFast.packedGroup 6 0x6414f8007040e1c1c37283e11d4a39940938db28013000401d8009028e001c080823707c2007400c824d002601942a1880d0796063c3db800c803b025444e8423003a00ac00c829f040e1c1c00380e700a2397a00ec00701ce3422006c913050a265c1834009800200ec113823700321dbc096400180760004004837c800300bc00f8019053e000416c803b003a059435f86ff05ba08bc0758025080e102c006802c805f0074004803b021e009645a801f80320a7c00082d9007600740b286bf0dfe0b740048007191633142418c81064e00ec00e8009021e00ec004801d0032000416c8165053e1afc16e8cc50a4e1c143ce8649000e322c2d285c702ae021c34b811b06560cc4189801f0071008603d800f0065007e2038678803b006400082d900120b7401d8661008e00ca000c00900320cc401d801f003a000401282db02ca00bc2f38031116a102c01d8ccf00fa10b4010402f80320a7c3da8000804b006414f8007004a0b9a000c03b0012007465f801900120a7c01d814b14221c143ce801f003a00bc62b82db02ca00d40038c8b0206061465d80010bfa320201ac03b083e32fc0818cba805f001c01d8c8b053e33142d28ed9197d007600c829f00120074284802f13e622d407280ad015100c620a864d113a127452d402f87be0072012c7b50279007600e8019053e0024293800702a60f842718e4e803b002400c8d9f053e00ec0a58a110dfe1c2c117801d1abd007e00f8019053e00ec01285090a5a311a012c01f0032009414f803b0012052c50887070d9e00c401a841907be00a40c0802f00de028a01ac019053e14241ef8d44806314b41ef8cec803f007c004803b1882315c0038c8b020a006414f802502ca060457a401f8062002400c829f0076052c50886ff0e163c94012822f003e0094004803500320a7c0038eaf1c9a367479b403580320a7c01d80090296284438381830836263a018c00900320a7c01d814b14221bfc385822f1a6a0074681401f800e02846b58ceb1b3e1cb400f83d91ac609541498d99117e366c2168f7c804b006416d8009007600942969050804b006414f803b02962844382879d000e00946608c570976322a012c007004a0f840738e4e804b0f846cf401f93ba0f7c6af40098032001c00f80090062009416e8026805b001c01d8cd5191e120c64140258076059400c800705ce00b401a8cdd19ae149c012403580320a7c003803b0a4200d464a814d033d00d6290804300320a7c003803b0d7e1bfc79180251922333c4f581f51909009600c829f0d7e1c0c3cb8007007619347978c5b004a323a018c0070032007c004822f053e00ac1f0802900620b7407580c7012208347d686ff0e063c8c3cb80351c6a15ac0294035800e00d472f8eff090638ca01ac0e50c9a1f447978e308063007c003801900120f84014829f05ce00b40188e651b6604140a98a52806300ac00c829f000e284438187970062397c0738dac8063149c00c829f000e19347978da9004a396a016c52f06cd009e0638026804b06148024009803e006414f8007007600240b280251926337429386bf0e0a1e7401b82dd0efe337a012c03b003e002400c829f000e0ca4382879d004a325401682dd051216940b28cd900e21472016c007007600240128c951896007c290816515be3182012c01f0012006414f83290e061e5c1958331062600b401b811b05ba00ec0b280070062459c20d802519b500c601d8165006200d42c78039083a01fc7d4864909ee033201cc99d113a079403c873d0dd2056c0db813902be08a201bc01f00760024341402d803e0024003803b1876006414f83290e0a1e74623826d189a0b7401640358076021c4458cda805b00ec3414009803e006414f802b07c2081c38386cf001235240148efd0e6200dc77a400987c200241eb8066801300641f0801f005200ac14f82070e0e1b94382879d006a149c3818797000e0c6400482dd0b9a38dc016841d0bf9002600f83e1005200ac00c829f040e149c38386e50e0a1e7401a86cf034e00e40a98008807318ac6d64035853e001c6a28d0904da352c16e86b919d900b677f80d51ded009632485a50199007e08f801905b6024416c822f053e001c01d8f03041a1bfc382879d003e00d40129167005a31f466f80670b4a0f3c2b08680805b001c01d9167006a00b420d8cdb16e2013c40483d518b100d6003803b051233746308b711929009600f801905b60b6401d8035004a317a01ac01f00320b6c14f82d900763c0c10687050f3a1c1c016803512ce28ac66d403580320b6416d829f00763c0c10687050f3a007c0168035023a2dc4003803b192100d6003803b18a2182c0fb402d800e00ec6268c3716e230ea012cc4919be047466b401f80320b6c14f82d900763c0c10687070dca001c012801f00320b6c14f82d900763c0c1068091045e001c1f081ed00ce20141de80b10e0e1b9437f802d1b923582016c5a501ca1c2c59083cf04aa15442b084310566359200fc01905b60a7c16c803b1e06083438386e5000e007c012c3e11cca37246d9401f80320b6c16c8007003e00940738966803f0f8400c82db053e0b6401d8f03041a1c1c372801f1b921c143ce826d1b59007e0038d73006a397a00ec0fd13b9006600c80bf000e00b400e801e805b006405f801d07c2)) (q (ReplayFast.packedGroup 5 0x2400d82850012002e00b88a08013044c0ac40058d56037c00280690cd20022000c0690036187c04f800b02e60adc150800d007e0f6c000401b801e0f6c002400b80520f6c00540198d22025a00bc2c5012d004e14f80f880230a7c89f40018002354a007c0011bbd00360008d588017000400b40098002023c6ef83d91bad001e11a80010012002c0038fbf0f82004c06580190c9a0da2003c00b0012001c117825700020a7c19981bd06f6032c0f8800f053e3f2c33a8673001a108c69e9106801b07c4007807d148a02f421a850103920bda005c001002606f41bd800900161f04003829f1f7e025c11780e11e760e042c083690282090c2b1834b076e0ee414b89f505fe04ca005c257000e0a7c0048001045e0dec0de809703e2003c1c0816d001610cc121833f023e0d62004c001001a0024003829f009a032a004c0090002001c006829f120e032a006c0110f820032008c01104ad00660008c7307c237fa009c00118ee0f847014011800e0a7c07b400da006001a004c00f04ad001e11a80bf0662001c16c80810022003c09885b8800f000400380bf00320cc41e280e10022003c1f08c77003e03ba003c0bf160e000404b800f1e06006412a8331045e0f1400980070e5605a43f682cd05b6002423c816b083a0ee40118049001a313c6328c7118ce0414090400d80020f841e24007812e0cc4450800f045e16e401e82db070a001c23c914108ea0ee4177846108c6006c06889f504860d245f884e90611002600083c5059a0b6c0048c7718f2182c071400980020f1400680e30011004e0008012800f00041e282cd05b6001c119800d2151006600c800101ea007e211837a80330cc400c825701ea069c21c835b02890066198825701ea003c7a684390289004e0e78ce2800f00040038c38801b00041e28153072900260008dcf015e356a003c00119c633f467990bb19f10006000803b046e001c04780191e9e04b2003c013001a001c20380e10ac60082003c025002600ac00c829f14221bfc79180090002001c01d8237003e2034130802705be05241ee83e11da238bc3738e4e804f0094000803b046e47c42138013003e0954130822104d220340158019053e2844382879d0dfe3c947918009000e042447185310c3e007401380c70592010403a864100ee426c1f5859d0a3a38c2013d051216204b40648e24804b004c01d824c803f0004003803b046e063c1264013800200ec11b80090032001c7a7846f07c2025c10e801d004e004a00ec06f093a09aa009c46f000200647a78013083a03d2009c00111520a141288a9f0495003601d837c8013000400481470056) (ReplayFast.packedGroup 2 0x380010012004c005800c800300040078003048e0f6c002400380023eec8aa861f012601ec005823700060054053400b80d2006a000d1550c3e002400580c51ad206b400c823701b60bb409f88d70001002e094801101a5002600381510012002c006c08f001e0074064400b82a2002c142400980d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25423 : (runProg 6 (evenMask 217) (s25423,get4 s25423 0) p25423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h84 h86 h88 h96 h104 h106 h110 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4259 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5577,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,Z6607,Z1920,Z1920⟩,⟨(R u127 Z3061 127),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4907 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,Z5864,Z1247,Z1247⟩,⟨(R Z2236 u108 108),Z6783,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3255 127),(R Z7648 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5053 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R Z6092 u116 116),Z1376,Z1376⟩,⟨(R u113 Z2527 113),Z6921,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R (R Z7852 u116 116) u118 118),Z3489,Z3489⟩⟩,⟨⟨Z688,(R (R Z5340 u22 22) u86 86),Z688,Z688⟩,⟨(R (R Z1548 u86 86) u96 96),Z6310,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u127 Z2847 127),(R Z7114 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4307 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),(R Z5719 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1957,(R (R Z6692 u110 110) u116 116),Z1957,Z1957⟩,⟨(R (R Z3122 u108 108) u116 116),Z7424,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1289,Z5971,Z1289,Z1289⟩,⟨Z2300,(R Z6825 u110 110),Z2300,Z2300⟩,⟨(R u63 Z3274 63),(R (R Z7683 u110 110) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z480,(R Z5104 u96 96),Z480,Z480⟩,⟨Z1406,Z6134,Z1406,Z1406⟩,⟨(R u49 Z2545 49),Z6983,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3574⟩,⟨⟨(R Z719 u110 110),(R (R (R Z5368 u22 22) u86 86) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1631 u24 24),Z6453,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2917 49),Z7136,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4738 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),Z5791,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2065 104),Z6721,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3177,(R Z7576 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z302 15),(R Z4982 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1305,(R Z6014 u110 110),Z1305,Z1305⟩,⟨Z2362,(R Z6845 u116 116),Z2362,Z2362⟩,⟨Z3352,(R (R Z7727 u110 110) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z551 79),Z5166,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R Z6175 u82 82),Z1478,Z1478⟩,⟨(R u113 Z2635 113),(R Z7014 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨(R u79 Z743 79),(R (R Z5403 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z6535,Z1808,Z1808⟩,⟨Z2965,(R (R Z7199 u82 82) u116 116),Z2965,Z2965⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4798 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),Z5825,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2112 106),(R Z6746 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7628 u110 110) u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5025 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1335 u82 82),Z6054,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6883 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3415,(R Z7768 u118 118),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5319 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R (R Z6224 u82 82) u116 116),Z1504,Z1504⟩,⟨Z2761,(R Z7065 u116 116),Z2761,Z2761⟩,Z3688⟩,⟨⟨(R u15 Z762 15),(R Z5510 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6567,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u106 Z3007 106),(R (R Z7236 u82 82) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,(R (R (R Z4059 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4267 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z5606 u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1929,(R Z6620 u116 116),Z1929,Z1929⟩,⟨Z3071,Z7321,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z227 65),(R Z4915 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1262,(R Z5942 u116 116),Z1262,Z1262⟩,⟨Z2241,Z6807,Z2241,Z2241⟩,⟨(R u127 Z3259 127),Z7652,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5075 u22 22) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,Z6099,Z1388,Z1388⟩,⟨(R u113 Z2531 113),(R Z6968 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496⟩,⟨⟨Z692,(R (R Z5348 u22 22) u86 86),Z692,Z692⟩,⟨Z1553,Z6346,Z1553,Z1553⟩,⟨Z2855,Z7118,Z2855,Z2855⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4470 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z5723 u96 96),Z961,Z961⟩,⟨(R Z2001 u40 40),(R (R Z6703 u116 116) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3128 63),Z7433,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z275,(R (R (R Z4950 u22 22) u76 76) u86 86),Z275,Z275⟩,⟨Z1293,Z5986,Z1293,Z1293⟩,⟨Z2319,Z6829,Z2319,Z2319⟩,⟨(R u127 Z3295 127),(R Z7687 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z484 u42 42),Z5111,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1418 u20 20),Z6139,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2549 49),(R Z6989 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3589⟩,⟨⟨(R Z723 u110 110),(R (R (R Z5372 u22 22) u86 86) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6483 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2927 49),(R Z7149 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3842⟩⟩,⟨⟨⟨Z88,(R Z4757 u96 96),Z88,Z88⟩,⟨Z1069,Z5804,Z1069,Z1069⟩,⟨(R u104 Z2076 104),(R Z6728 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3195,(R Z7586 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z317 15),(R Z4990 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1310,(R Z6019 u116 116),Z1310,Z1310⟩,⟨(R Z2369 u42 42),(R Z6853 u116 116),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3373,(R Z7737 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R Z562 u76 76),Z5181,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1482,(R Z6194 u82 82),Z1482,Z1482⟩,⟨(R u36 Z2664 36),(R (R Z7034 u116 116) u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3635⟩,⟨⟨(R u79 Z747 79),(R (R Z5408 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),Z6540,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2988 u42 42),(R Z7218 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4870,Z141,Z141⟩,⟨(R u88 Z1162 88),Z5829,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2170 106),(R Z6752 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3238 63),(R Z7632 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z5031 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1340 u82 82),Z6064,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u104 Z2500 104),Z6890,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3434,(R (R Z7794 u116 116) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5325 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,Z6242,Z1512,Z1512⟩,⟨(R Z2776 u22 22),Z7096,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3704⟩,⟨⟨(R u15 Z766 15),Z5520,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1893,Z6579,Z1893,Z1893⟩,⟨(R u106 Z3011 106),(R (R Z7245 u82 82) u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4278 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5648,Z917,Z917⟩,⟨Z1933,(R Z6659 u110 110),Z1933,Z1933⟩,⟨(R u44 Z3091 44),Z7342,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4920 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,Z5956,Z1273,Z1273⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6814 u110 110),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3266 63),Z7659,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5080 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z6110,Z1393,Z1393⟩,⟨(R u113 Z2535 113),Z6973,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3521⟩,⟨⟨Z702,(R (R (R Z5352 u22 22) u86 86) u96 96),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6411,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7124 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5728 u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2007 104),(R Z6708 u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3152 127),(R Z7465 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z288,(R Z4970 u76 76),Z288,Z288⟩,⟨Z1297,Z5994,Z1297,Z1297⟩,⟨(R Z2345 u110 110),(R Z6835 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3319,(R Z7694 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z504 106),Z5136,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u84 Z1435 84),(R Z6158 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6993,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3596⟩,⟨⟨(R u15 Z730 15),(R (R Z5386 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6495,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2943 113),(R Z7169 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1074 u86 86),Z5808,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6735,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3200,Z7596,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5006 u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1318,Z6026,Z1318,Z1318⟩,⟨(R Z2374 u42 42),(R Z6860 u116 116),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3380,(R Z7745 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z579,Z5188,Z579,Z579⟩,⟨Z1494,(R Z6200 u82 82),Z1494,Z1494⟩,⟨(R u49 Z2707 49),(R Z7042 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨(R u79 Z751 79),(R (R Z5412 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1821 36),(R Z6555 u110 110),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2992,(R Z7226 u82 82),Z2992,Z2992⟩,(R (R Z3911 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4877,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5834,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6756 u82 82),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 Z3247 63),Z7637,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z5043 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1356,Z6071,Z1356,Z1356⟩,⟨(R u49 Z2512 49),Z6900,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3455,(R (R Z7812 u110 110) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1524 u22 22),Z6262,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u63 Z2811 63),(R Z7103 u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3739⟩,⟨⟨(R u79 Z788 79),(R Z5540 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1900,(R Z6588 u110 110),Z1900,Z1900⟩,⟨(R u63 Z3025 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4298 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5683,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1943,(R Z6667 u118 118),Z1943,Z1943⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7396 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z256,(R (R (R Z4940 u22 22) u76 76) u86 86),Z256,Z256⟩,⟨Z1285,(R Z5962 u82 82),Z1285,Z1285⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6818,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3270 63),Z7666,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5085 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,Z6126,Z1398,Z1398⟩,⟨(R u113 Z2540 113),(R Z6979 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3553⟩,⟨⟨Z709,(R (R Z5361 u22 22) u86 86),Z709,Z709⟩,⟨(R Z1627 u24 24),(R Z6438 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7128,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5748 u96 96),Z1023,Z1023⟩,⟨(R u104 Z2058 104),(R Z6714 u82 82),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z3163 127),Z7567,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4977 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1301,Z6000,Z1301,Z1301⟩,⟨Z2352,Z6839,Z2352,Z2352⟩,⟨Z3324,(R Z7702 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z518 15),Z5159,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,(R Z6163 u118 118),Z1464,Z1464⟩,⟨(R u49 Z2610 49),(R Z7006 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩,⟨⟨(R u15 Z737 15),(R (R Z5393 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1756 106),(R Z6522 u116 116),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2953 113),(R Z7176 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4794 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,Z5814,Z1142,Z1142⟩,⟨(R Z2105 u42 42),Z6739,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7608 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z349,(R (R Z5010 u76 76) u96 96),Z349,Z349⟩,⟨Z1326,(R Z6034 u82 82),Z1326,Z1326⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6879 u110 110) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R (R Z7764 u110 110) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5314 u22 22) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,(R (R Z6218 u82 82) u110 110),Z1499,Z1499⟩,⟨(R u113 Z2743 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3670⟩,⟨⟨Z758,(R (R Z5416 u22 22) u86 86),Z758,Z758⟩,⟨(R u36 Z1828 36),(R Z6562 u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u106 Z3003 106),(R Z7230 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4891,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,Z5858,Z1235,Z1235⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6763 u82 82),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3251 127),Z7642,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z5049 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1367,(R Z6086 u110 110),Z1367,Z1367⟩,⟨(R u49 Z2519 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3464,(R (R Z7837 u110 110) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5336 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1533,(R Z6284 u116 116),Z1533,Z1533⟩,⟨(R u127 Z2834 127),Z7107,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3746⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5562,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R Z6594 u118 118),Z1911,Z1911⟩,⟨(R u127 Z3050 127),(R Z7264 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4262 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5583,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R Z6615 u110 110),Z1922,Z1922⟩,⟨(R u127 Z3062 127),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4908 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,Z5865,Z1248,Z1248⟩,⟨(R Z2237 u108 108),Z6785,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7649 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z5056 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,(R Z6095 u118 118),Z1381,Z1381⟩,⟨(R u113 Z2528 113),Z6922,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3491⟩,⟨⟨Z689,(R (R (R Z5341 u22 22) u86 86) u96 96),Z689,Z689⟩,⟨(R Z1549 u96 96),Z6311,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u127 Z2849 127),(R Z7115 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4308 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z951 84),(R Z5720 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z1963 104),(R (R Z6695 u110 110) u118 118),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7430 u110 110),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1290,Z5978,Z1290,Z1290⟩,⟨Z2303,(R Z6826 u116 116),Z2303,Z2303⟩,⟨(R u127 Z3291 127),(R Z7684 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z481 u42 42),Z5106,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1407,Z6135,Z1407,Z1407⟩,⟨(R u49 Z2546 49),Z6984,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3575⟩,⟨⟨(R Z720 u110 110),(R (R (R Z5369 u22 22) u86 86) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2920 49),(R Z7142 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4740 u76 76) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,Z5792,Z1063,Z1063⟩,⟨(R u104 Z2070 104),Z6722,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3188,Z7577,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z305 15),(R Z4986 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1306,(R Z6015 u110 110),Z1306,Z1306⟩,⟨Z2363,(R Z6846 u118 118),Z2363,Z2363⟩,⟨Z3353,(R (R Z7728 u110 110) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z555 79),Z5178,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,(R Z6182 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2636 113),(R Z7024 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3619⟩,⟨⟨(R u79 Z744 79),(R (R Z5404 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1811,Z6536,Z1811,Z1811⟩,⟨Z2978,(R Z7215 u82 82),Z2978,Z2978⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),Z5826,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2113 106),Z6747,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7629 u110 110),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5027 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1336 u82 82),Z6058,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6884 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R Z7773 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5321 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R (R Z6226 u82 82) u118 118),Z1506,Z1506⟩,⟨Z2767,Z7072,Z2767,Z2767⟩,Z3697⟩,⟨⟨(R u15 Z763 15),Z5512,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,⟨(R u106 Z3008 106),(R Z7237 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5607 u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1930,(R Z6623 u118 118),Z1930,Z1930⟩,⟨(R u44 Z3085 44),Z7322,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4916 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1264,Z5951,Z1264,Z1264⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6808,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3263 127),(R Z7656 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5076 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z6102 u82 82),Z1389,Z1389⟩,⟨(R u113 Z2532 113),Z6970,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498⟩,⟨⟨Z694,(R (R Z5349 u22 22) u86 86),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6402,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2859,Z7119,Z2859,Z2859⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4542 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,(R Z5724 u96 96),Z962,Z962⟩,⟨(R Z2002 u40 40),(R (R Z6704 u116 116) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3137 63),Z7434,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z277,(R (R (R Z4951 u22 22) u76 76) u86 86),Z277,Z277⟩,⟨Z1294,Z5990,Z1294,Z1294⟩,⟨(R Z2342 u110 110),Z6830,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3296 127),Z7688,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z5116 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u84 Z1422 84),Z6147,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2550 49),(R Z6990 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3591⟩,⟨⟨(R u15 Z726 15),(R (R Z5382 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6484 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2929 49),Z7151,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4784 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1070 u86 86),Z5805,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z6729 u118 118),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3196,Z7587,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4991 u76 76) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1311,(R Z6020 u116 116),Z1311,Z1311⟩,⟨(R Z2370 u42 42),(R Z6854 u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3375,(R Z7738 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z567,Z5182,Z567,Z567⟩,⟨Z1490,(R Z6195 u82 82),Z1490,Z1490⟩,⟨(R Z2669 u20 20),(R Z7035 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3637⟩,⟨⟨(R u79 Z748 79),(R (R Z5409 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),Z6546,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2989 u42 42),(R (R Z7223 u82 82) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3882⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4871,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u88 Z1165 88),Z5830,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2171 106),(R Z6753 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3239 63),Z7633,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5032 u76 76),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1341,Z6066,Z1341,Z1341⟩,⟨(R (R Z2503 u108 108) u110 110),Z6891,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3437,(R Z7795 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5326 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,Z6246,Z1513,Z1513⟩,⟨(R Z2777 u22 22),Z7097,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3706⟩,⟨⟨(R u15 Z767 15),Z5528,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1894,Z6580,Z1894,Z1894⟩,⟨Z3013,(R Z7247 u82 82),Z3013,Z3013⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4282 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,(R Z5659 u96 96),Z934,Z934⟩,⟨Z1934,(R Z6662 u116 116),Z1934,Z1934⟩,⟨Z3093,(R Z7351 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,Z5958,Z1274,Z1274⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6815 u116 116),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3267 63),(R Z7663 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5082 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z6111,Z1394,Z1394⟩,⟨(R u113 Z2536 113),Z6974,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3524⟩,⟨⟨Z703,(R (R Z5354 u22 22) u86 86),Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6414,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7125 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),(R Z5738 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2009 104),(R Z6710 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3153 127),(R (R Z7483 u110 110) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z291,(R Z4971 u76 76),Z291,Z291⟩,⟨Z1298,Z5995,Z1298,Z1298⟩,⟨Z2347,(R Z6836 u116 116),Z2347,Z2347⟩,⟨Z3320,(R Z7695 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z505 106),(R Z5139 u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6159 u116 116),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2594,(R Z6997 u110 110),Z2594,Z2594⟩,Z3598⟩,⟨⟨(R u15 Z731 15),(R (R Z5387 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z6503,Z1712,Z1712⟩,⟨(R u113 Z2946 113),(R (R Z7170 u116 116) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4790 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,Z5810,Z1075,Z1075⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6736,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3201,(R Z7601 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5007 u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1320,Z6027,Z1320,Z1320⟩,⟨Z2401,(R Z6861 u118 118),Z2401,Z2401⟩,⟨Z3392,(R Z7746 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u44 Z580 44),Z5189,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1495,(R Z6202 u82 82),Z1495,Z1495⟩,⟨(R u49 Z2719 49),(R Z7043 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩,⟨⟨(R u79 Z752 79),(R (R Z5413 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1822 36),(R Z6558 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u106 Z2994 106),(R Z7227 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4878,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5853,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R Z6760 u82 82) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3248 127),(R Z7639 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z5045 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1363,Z6072,Z1363,Z1363⟩,⟨(R u49 Z2514 49),(R Z6904 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R (R Z7813 u110 110) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5331 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),Z6270,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 Z2814 63),(R Z7104 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3741⟩,⟨⟨(R u79 Z793 79),Z5553,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1905,(R Z6590 u116 116),Z1905,Z1905⟩,⟨(R u63 Z3037 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4300 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),Z5704,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1944,Z6670,Z1944,Z1944⟩,⟨(R Z3119 u116 116),Z7412,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z262,(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),Z262,Z262⟩,⟨Z1286,(R Z5964 u82 82),Z1286,Z1286⟩,⟨(R u44 Z2261 44),Z6819,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3271 63),(R Z7674 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z459,(R (R Z5086 u22 22) u86 86),Z459,Z459⟩,⟨Z1400,Z6127,Z1400,Z1400⟩,⟨(R u49 Z2542 49),(R Z6980 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3560⟩,⟨⟨Z711,(R (R Z5362 u22 22) u86 86),Z711,Z711⟩,⟨(R Z1628 u24 24),(R Z6440 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7129,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R Z5749 u96 96),Z1038,Z1038⟩,⟨(R u104 Z2059 104),Z6718,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3164 127),Z7568,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4978 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1302,Z6006,Z1302,Z1302⟩,⟨Z2356,Z6840,Z2356,Z2356⟩,⟨Z3325,(R Z7708 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z519 15),Z5160,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,Z6166,Z1465,Z1465⟩,⟨(R u113 Z2632 113),(R Z7007 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3615⟩,⟨⟨(R u15 Z739 15),(R (R Z5394 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1761 u100 100),(R Z6523 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2955 113),(R Z7177 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4795 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1150 u24 24),Z5816,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2107 u42 42),Z6740,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3225 u118 118),(R Z7609 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z353,(R (R Z5011 u76 76) u96 96),Z353,Z353⟩,⟨Z1327,(R Z6035 u82 82),Z1327,Z1327⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6880 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R Z7765 u110 110),Z3397,Z3397⟩⟩,⟨⟨Z586,(R (R Z5315 u22 22) u86 86),Z586,Z586⟩,⟨Z1500,(R (R Z6219 u82 82) u110 110),Z1500,Z1500⟩,⟨(R u113 Z2744 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩,⟨⟨(R u15 Z759 15),(R (R Z5417 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6563 u118 118),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z3004,(R Z7232 u82 82),Z3004,Z3004⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4893,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,Z5859,Z1236,Z1236⟩,⟨Z2189,Z6769,Z2189,Z2189⟩,⟨(R u127 Z3252 127),Z7643,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5050 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1369,(R Z6087 u110 110),Z1369,Z1369⟩,⟨(R u49 Z2524 49),(R (R Z6915 u82 82) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R (R Z7840 u116 116) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z671,(R (R Z5337 u22 22) u86 86),Z671,Z671⟩,⟨Z1536,(R Z6286 u118 118),Z1536,Z1536⟩,⟨(R u127 Z2837 127),Z7108,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3747⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5565,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R Z6595 u118 118),Z1912,Z1912⟩,⟨(R u127 Z3051 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4263 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5599 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R Z6618 u116 116),Z1923,Z1923⟩,⟨(R u127 Z3063 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4909 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1259,Z5871,Z1259,Z1259⟩,⟨(R Z2238 u108 108),(R Z6789 u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3257 127),(R Z7650 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5073 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z6096 u118 118),Z1382,Z1382⟩,⟨(R u113 Z2529 113),(R Z6943 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3493⟩,⟨⟨Z690,(R (R Z5343 u22 22) u86 86),Z690,Z690⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6335 u110 110),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 Z2850 127),(R Z7116 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R (R Z4310 u22 22) u86 86),Z35,Z35⟩,⟨(R u84 Z952 84),(R Z5721 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6699 u110 110),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3124,(R Z7431 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4948 u22 22) u76 76) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1291,Z5982,Z1291,Z1291⟩,⟨Z2304,(R Z6827 u118 118),Z2304,Z2304⟩,⟨(R u127 Z3292 127),(R (R Z7685 u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z482 u42 42),Z5107,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1410,Z6136,Z1410,Z1410⟩,⟨(R u49 Z2547 49),Z6986,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3579⟩,⟨⟨(R Z721 u110 110),(R (R (R Z5370 u22 22) u86 86) u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6477 u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2921 49),(R Z7143 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4750 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,Z5802,Z1064,Z1064⟩,⟨(R u104 Z2071 104),Z6723,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3191,(R Z7584 u110 110),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z308 15),(R Z4987 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1307,(R Z6016 u110 110),Z1307,Z1307⟩,⟨Z2364,Z6847,Z2364,Z2364⟩,⟨Z3357,(R (R Z7730 u116 116) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z556 79),Z5179,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,(R Z6186 u82 82),Z1480,Z1480⟩,⟨(R Z2645 u116 116),(R (R Z7031 u110 110) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3620⟩,⟨⟨(R u79 Z745 79),(R (R Z5405 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),Z6538,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2986 u42 42),(R Z7216 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4836,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),Z5827,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2115 106),(R Z6748 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3234 63),(R (R Z7630 u116 116) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z5028 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1338 u82 82),Z6062,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,⟨Z3418,(R (R Z7791 u110 110) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5323 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,(R Z6230 u82 82),Z1507,Z1507⟩,⟨Z2774,(R Z7079 u116 116),Z2774,Z2774⟩,Z3701⟩,⟨⟨(R u15 Z764 15),Z5517,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1873,Z6571,Z1873,Z1873⟩,⟨Z3009,(R Z7238 u82 82),Z3009,Z3009⟩,(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4271 u22 22) u86 86) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),Z5620,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1931,(R Z6624 u118 118),Z1931,Z1931⟩,⟨Z3086,Z7333,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z233 65),(R Z4917 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1265,Z5954,Z1265,Z1265⟩,⟨(R u44 Z2248 44),Z6809,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3264,(R Z7657 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z6103 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2533 113),Z6971,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3500⟩,⟨⟨Z695,(R (R Z5350 u22 22) u86 86),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6406,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2860,Z7120,Z2860,Z2860⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4638,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5726 u96 96),Z969,Z969⟩,⟨(R u104 Z2004 104),(R Z6706 u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3140 63),(R Z7441 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z282,(R Z4966 u76 76),Z282,Z282⟩,⟨Z1295,Z5991,Z1295,Z1295⟩,⟨(R Z2343 u110 110),Z6831,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3298 127),Z7689,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u106 Z492 106),Z5125,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1424,(R Z6154 u110 110),Z1424,Z1424⟩,⟨(R u49 Z2551 49),Z6991,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3593⟩,⟨⟨(R u15 Z727 15),(R (R Z5384 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6490,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2930 49),(R (R Z7167 u110 110) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4785 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1071 u86 86),Z5806,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6730,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3197,(R Z7593 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z335 79),(R Z5001 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1315,(R Z6022 u118 118),Z1315,Z1315⟩,⟨(R Z2371 u42 42),Z6855,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3376,(R Z7739 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u44 Z569 44),Z5183,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1491,(R Z6198 u82 82),Z1491,Z1491⟩,⟨Z2700,(R Z7040 u82 82),Z2700,Z2700⟩,Z3639⟩,⟨⟨(R u79 Z749 79),(R (R Z5410 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z6547,Z1817,Z1817⟩,⟨(R Z2990 u42 42),(R (R Z7224 u82 82) u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3885⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4872,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1168,Z5832,Z1168,Z1168⟩,⟨(R u106 Z2172 106),(R Z6754 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3241 63),Z7634,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z390,(R Z5035 u76 76),Z390,Z390⟩,⟨Z1343,Z6067,Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R Z6898 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z7796 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5327 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,Z6250,Z1516,Z1516⟩,⟨(R Z2778 u22 22),Z7098,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3735⟩,⟨⟨(R u15 Z768 15),(R Z5533 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1896,(R Z6586 u110 110),Z1896,Z1896⟩,⟨Z3018,(R Z7248 u82 82),Z3018,Z3018⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4290 u22 22) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z5661 u96 96),Z935,Z935⟩,⟨Z1941,(R Z6663 u116 116),Z1941,Z1941⟩,⟨Z3101,(R Z7359 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z244,(R (R (R Z4938 u22 22) u76 76) u86 86),Z244,Z244⟩,⟨Z1282,Z5959,Z1282,Z1282⟩,⟨(R u44 Z2252 44),(R Z6816 u118 118),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3268 63),(R Z7664 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5083 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z6118,Z1395,Z1395⟩,⟨(R u113 Z2537 113),Z6976,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3536⟩,⟨⟨Z705,(R (R Z5355 u22 22) u86 86),Z705,Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6434 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7126 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4692,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5739 u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2010 104),(R Z6711 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3154 127),(R (R Z7486 u116 116) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4974 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1299,Z5998,Z1299,Z1299⟩,⟨Z2350,(R Z6837 u118 118),Z2350,Z2350⟩,⟨Z3321,Z7696,Z3321,Z3321⟩⟩,⟨⟨(R Z506 u76 76),(R Z5144 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1447,(R Z6160 u116 116),Z1447,Z1447⟩,⟨(R u49 Z2597 49),(R Z6998 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3602⟩,⟨⟨(R u15 Z732 15),(R (R Z5388 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),(R Z6519 u110 110),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2947 113),(R Z7171 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4791 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,Z5812,Z1129,Z1129⟩,⟨Z2083,Z6737,Z2083,Z2083⟩,⟨Z3210,(R Z7602 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5008 u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1321,Z6030,Z1321,Z1321⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6862,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3393,(R Z7756 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u44 Z581 44),Z5192,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1496,(R Z6203 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2738 113),(R Z7044 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R u79 Z753 79),(R (R Z5414 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6559 u116 116),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2995,(R Z7228 u82 82),Z2995,Z2995⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,Z4879,Z194,Z194⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5855,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R Z6761 u82 82) u116 116),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3249 127),(R Z7640 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z5046 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1364,Z6078,Z1364,Z1364⟩,⟨(R u49 Z2515 49),(R Z6905 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R (R Z7815 u116 116) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5332 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1526 u22 22),(R Z6278 u110 110),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u63 Z2815 63),(R Z7105 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3742⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5558,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1906,(R Z6591 u116 116),Z1906,Z1906⟩,⟨(R u127 Z3045 127),(R Z7256 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4302 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z5707,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z1951 104),(R (R Z6690 u110 110) u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z3120 u108 108),Z7413,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z265,(R (R (R Z4943 u22 22) u76 76) u86 86),Z265,Z265⟩,⟨Z1287,Z5966,Z1287,Z1287⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6820,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3272 63),(R Z7676 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z460,(R (R Z5087 u22 22) u86 86),Z460,Z460⟩,⟨Z1401,Z6130,Z1401,Z1401⟩,⟨(R u49 Z2543 49),Z6981,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3563⟩,⟨⟨Z714,(R (R (R Z5364 u22 22) u86 86) u96 96),Z714,Z714⟩,⟨Z1629,(R Z6442 u118 118),Z1629,Z1629⟩,⟨Z2912,(R Z7133 u110 110),Z2912,Z2912⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4733 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1044 u22 22),(R Z5752 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2060 104),Z6719,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3165 127),Z7570,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4979 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1303,Z6007,Z1303,Z1303⟩,⟨Z2357,Z6842,Z2357,Z2357⟩,⟨Z3326,(R Z7709 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z531 15),Z5161,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z6170 u82 82),Z1470,Z1470⟩,⟨(R u113 Z2633 113),(R Z7012 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3616⟩,⟨⟨(R u15 Z741 15),(R (R Z5395 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z6530,Z1765,Z1765⟩,⟨(R u113 Z2956 113),(R Z7178 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4796 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),Z5823,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2108 u42 42),(R Z6744 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3226 u110 110),Z7611,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5023 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1330,Z6038,Z1330,Z1330⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6881 u116 116) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3399,(R (R Z7766 u116 116) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z618,(R (R (R Z5316 u22 22) u86 86) u96 96),Z618,Z618⟩,⟨Z1501,(R (R Z6222 u82 82) u116 116),Z1501,Z1501⟩,⟨(R u113 Z2745 113),(R Z7052 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩,⟨⟨(R u15 Z760 15),Z5441,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6564 u118 118),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u106 Z3005 106),(R (R Z7234 u82 82) u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4894,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1238,Z5862,Z1238,Z1238⟩,⟨(R u44 Z2191 44),(R Z6776 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3253 127),Z7644,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5051 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1370,(R Z6090 u116 116),Z1370,Z1370⟩,⟨(R u113 Z2525 113),(R Z6916 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,(R (R (R Z7849 u110 110) u116 116) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z676,(R (R Z5338 u22 22) u86 86),Z676,Z676⟩,⟨Z1545,Z6290,Z1545,Z1545⟩,⟨(R u127 Z2840 127),Z7109,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3749⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5573,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R Z6596 u118 118),Z1918,Z1918⟩,⟨(R u127 Z3056 127),(R (R Z7280 u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4255 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4266 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5604 u96 96),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1924,(R Z6619 u116 116),Z1924,Z1924⟩,⟨Z3068,(R (R Z7292 u82 82) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4910 u76 76) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1260,Z5915,Z1260,Z1260⟩,⟨(R Z2240 u108 108),(R Z6791 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3258 127),Z7651,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5074 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,Z6098,Z1383,Z1383⟩,⟨(R u113 Z2530 113),Z6960,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3495⟩,⟨⟨Z691,(R (R Z5344 u22 22) u86 86),Z691,Z691⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6338 u116 116),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u127 Z2852 127),Z7117,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4400,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z953 84),(R Z5722 u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1977,(R (R Z6702 u116 116) u118 118),Z1977,Z1977⟩,⟨(R u63 Z3127 63),(R Z7432 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1292,Z5983,Z1292,Z1292⟩,⟨Z2318,Z6828,Z2318,Z2318⟩,⟨(R u127 Z3293 127),(R Z7686 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z483 u42 42),Z5109,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1413,Z6138,Z1413,Z1413⟩,⟨(R u49 Z2548 49),(R Z6988 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3585⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5371 u22 22) u86 86) u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6482 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2926 49),Z7144,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3832⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4752 u22 22) u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1065,Z5803,Z1065,Z1065⟩,⟨(R u104 Z2072 104),(R Z6727 u110 110),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3194,(R Z7585 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z309 15),(R Z4989 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1308,(R Z6018 u116 116),Z1308,Z1308⟩,⟨Z2368,(R Z6852 u110 110),Z2368,Z2368⟩,⟨Z3372,(R Z7731 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z557 79),Z5180,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,(R Z6190 u82 82),Z1481,Z1481⟩,⟨(R u36 Z2655 36),(R (R Z7032 u110 110) u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3632⟩,⟨⟨(R u79 Z746 79),(R (R Z5406 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),Z6539,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2987,(R Z7217 u82 82),Z2987,Z2987⟩,Z3880⟩⟩,⟨⟨⟨Z139,(R Z4850 u96 96),Z139,Z139⟩,⟨(R u88 Z1161 88),Z5828,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R Z6751 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3235 63),(R Z7631 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u104 Z383 104),(R Z5030 u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1339 u82 82),Z6063,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2478 u40 40),Z6889,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3420,(R (R Z7792 u110 110) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5324 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z6231 u82 82),Z1510,Z1510⟩,⟨(R Z2775 u22 22),Z7095,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3703⟩,⟨⟨(R u15 Z765 15),Z5519,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1892,Z6572,Z1892,Z1892⟩,⟨(R u106 Z3010 106),(R (R Z7244 u82 82) u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z889 u22 22),Z5628,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1932,Z6627,Z1932,Z1932⟩,⟨(R u44 Z3087 44),(R Z7339 u110 110),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4919 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,Z5955,Z1268,Z1268⟩,⟨(R u44 Z2249 44),Z6810,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3265 63),(R Z7658 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5079 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z6106,Z1392,Z1392⟩,⟨(R u113 Z2534 113),Z6972,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨Z697,(R (R Z5351 u22 22) u86 86),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6410,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2870,Z7122,Z2870,Z2870⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4676,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5727 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2006 104),(R Z6707 u116 116),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3151 127),(R Z7450 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z284,(R (R Z4968 u76 76) u96 96),Z284,Z284⟩,⟨Z1296,Z5992,Z1296,Z1296⟩,⟨(R Z2344 u110 110),Z6833,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3317,(R Z7693 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z503 106),Z5126,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1429 84),(R Z6155 u110 110),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2575 113),Z6992,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩,⟨⟨(R u15 Z728 15),(R (R Z5385 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6494,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2932 49),(R (R Z7168 u110 110) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4786 u22 22) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1072 u86 86),Z5807,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z6731 u82 82),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3199,(R Z7594 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5003 u76 76) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1317,(R Z6023 u118 118),Z1317,Z1317⟩,⟨Z2372,(R Z6859 u110 110),Z2372,Z2372⟩,⟨Z3378,(R Z7744 u110 110),Z3378,Z3378⟩⟩,⟨⟨Z577,Z5186,Z577,Z577⟩,⟨Z1492,(R Z6199 u82 82),Z1492,Z1492⟩,⟨(R u49 Z2706 49),(R Z7041 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩,⟨⟨(R u79 Z750 79),(R (R Z5411 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6554 u110 110),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2991 u42 42),(R (R Z7225 u82 82) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3886⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4874,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1181,Z5833,Z1181,Z1181⟩,⟨(R u106 Z2182 106),(R Z6755 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3244 63),Z7635,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z5042 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1355,Z6068,Z1355,Z1355⟩,⟨(R u49 Z2511 49),(R Z6899 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,(R Z7805 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5328 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,Z6254,Z1519,Z1519⟩,⟨(R Z2779 u22 22),Z7099,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3737⟩,⟨⟨(R u79 Z786 79),(R Z5538 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,(R Z6587 u110 110),Z1899,Z1899⟩,⟨(R u63 Z3024 63),(R (R Z7253 u82 82) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4294 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z939 u20 20),Z5681,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1942,(R Z6664 u116 116),Z1942,Z1942⟩,⟨Z3110,(R (R Z7395 u116 116) u118 118),Z3110,Z3110⟩⟩,⟨⟨Z247,(R (R (R Z4939 u22 22) u76 76) u86 86),Z247,Z247⟩,⟨Z1283,Z5960,Z1283,Z1283⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6817,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3269 63),(R Z7665 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5084 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,Z6119,Z1397,Z1397⟩,⟨(R u113 Z2538 113),(R Z6978 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3542⟩,⟨⟨Z708,(R (R Z5360 u22 22) u86 86),Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6435 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7127,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4696,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z5743 u96 96),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z2029,Z6713,Z2029,Z2029⟩,⟨(R u127 Z3162 127),(R Z7487 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z295,(R Z4975 u76 76),Z295,Z295⟩,⟨Z1300,Z5999,Z1300,Z1300⟩,⟨Z2351,Z6838,Z2351,Z2351⟩,⟨Z3323,(R Z7701 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z512,(R Z5146 u96 96),Z512,Z512⟩,⟨Z1452,(R Z6162 u118 118),Z1452,Z1452⟩,⟨(R u49 Z2598 49),(R Z6999 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩,⟨⟨(R u15 Z735 15),(R (R Z5389 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1755 106),(R Z6521 u116 116),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2952 113),(R Z7172 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4793 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,Z5813,Z1141,Z1141⟩,⟨(R Z2104 u42 42),Z6738,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3216,Z7604,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5009 u76 76) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1324,Z6031,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6878 u110 110) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3394,(R (R Z7763 u110 110) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z5313 u22 22) u86 86),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1497,(R Z6210 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2739 113),(R (R Z7049 u82 82) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3666⟩,⟨⟨(R u79 Z757 79),(R (R Z5415 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6560 u116 116),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u106 Z2997 106),(R Z7229 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4889,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5857,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6762 u82 82) u118 118),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3250 127),(R Z7641 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5047 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1366,Z6079,Z1366,Z1366⟩,⟨(R u49 Z2518 49),(R Z6906 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3462,(R Z7816 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5334 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1532,(R Z6282 u116 116),Z1532,Z1532⟩,⟨(R u63 Z2826 63),Z7106,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3745⟩,⟨⟨Z811,Z5560,Z811,Z811⟩,⟨Z1907,(R Z6592 u116 116),Z1907,Z1907⟩,⟨(R u127 Z3049 127),(R (R Z7262 u82 82) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4127 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4306 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z949 84),(R Z5717 u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z1954 104),(R (R Z6691 u110 110) u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7422,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z269,(R (R (R Z4944 u22 22) u76 76) u86 86),Z269,Z269⟩,⟨Z1288,Z5970,Z1288,Z1288⟩,⟨Z2295,Z6821,Z2295,Z2295⟩,⟨(R u63 Z3273 63),(R (R Z7682 u110 110) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z471,Z5102,Z471,Z471⟩,⟨Z1404,Z6131,Z1404,Z1404⟩,⟨(R u49 Z2544 49),Z6982,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3572⟩,⟨⟨Z718,(R (R (R Z5365 u22 22) u86 86) u96 96),Z718,Z718⟩,⟨(R Z1630 u24 24),Z6446,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2914 49),(R Z7134 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u22 22),Z5790,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2064 104),Z6720,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3166 127),(R Z7575 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4980 u76 76) u96 96),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1304,Z6008,Z1304,Z1304⟩,⟨Z2358,(R Z6844 u110 110),Z2358,Z2358⟩,⟨Z3327,(R Z7710 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z550 79),Z5164,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z6174 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R Z7013 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3617⟩,⟨⟨(R u79 Z742 79),(R (R Z5396 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,Z6534,Z1791,Z1791⟩,⟨(R u113 Z2958 113),(R (R Z7185 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4797 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z5824,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2110 106),(R Z6745 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7627 u110 110) u116 116),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5024 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1333,Z6050,Z1333,Z1333⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6882 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,(R Z7767 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5318 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1503,(R (R Z6223 u82 82) u116 116),Z1503,Z1503⟩,⟨(R Z2750 u118 118),Z7058,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3686⟩,⟨⟨(R u15 Z761 15),Z5499,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),Z6566,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3006,(R (R Z7235 u82 82) u116 116),Z3006,Z3006⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1241,Z5863,Z1241,Z1241⟩,⟨Z2230,Z6782,Z2230,Z2230⟩,⟨(R u127 Z3254 127),Z7646,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z406,(R Z5052 u76 76),Z406,Z406⟩,⟨Z1371,(R Z6091 u116 116),Z1371,Z1371⟩,⟨(R u113 Z2526 113),Z6920,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R (R Z7850 u110 110) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z682,(R (R Z5339 u22 22) u86 86),Z682,Z682⟩,⟨(R (R Z1547 u86 86) u96 96),Z6291,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u127 Z2846 127),Z7110,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5576,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,Z6599,Z1919,Z1919⟩,⟨(R u127 Z3057 127),(R (R (R Z7287 u82 82) u110 110) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4258 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25423 ok25423)
